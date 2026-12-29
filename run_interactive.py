import ctypes
import ctypes.wintypes as wt
import os
import subprocess
import sys
import threading
import time

ROOT = os.path.dirname(os.path.abspath(__file__))
SAMPLE_DIR = os.path.join(ROOT, '1846_samples')
WORK_DIR = os.path.join(ROOT, 'eval_work')
os.makedirs(WORK_DIR, exist_ok=True)

JOB_OBJECT_LIMIT_PROCESS_MEMORY = 0x100
JOB_OBJECT_LIMIT_JOB_MEMORY = 0x200
JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE = 0x2000


class JOBOBJECT_BASIC_LIMIT_INFORMATION(ctypes.Structure):
    _fields_ = [
        ('PerProcessUserTimeLimit', ctypes.c_longlong),
        ('PerJobUserTimeLimit', ctypes.c_longlong),
        ('LimitFlags', wt.DWORD),
        ('MinimumWorkingSetSize', ctypes.c_size_t),
        ('MaximumWorkingSetSize', ctypes.c_size_t),
        ('ActiveProcessLimit', wt.DWORD),
        ('Affinity', ctypes.c_size_t),
        ('PriorityClass', wt.DWORD),
        ('SchedulingClass', wt.DWORD),
    ]


class IO_COUNTERS(ctypes.Structure):
    _fields_ = [
        ('ReadOperationCount', ctypes.c_ulonglong),
        ('WriteOperationCount', ctypes.c_ulonglong),
        ('OtherOperationCount', ctypes.c_ulonglong),
        ('ReadTransferCount', ctypes.c_ulonglong),
        ('WriteTransferCount', ctypes.c_ulonglong),
        ('OtherTransferCount', ctypes.c_ulonglong),
    ]


class JOBOBJECT_EXTENDED_LIMIT_INFORMATION(ctypes.Structure):
    _fields_ = [
        ('BasicLimitInformation', JOBOBJECT_BASIC_LIMIT_INFORMATION),
        ('IoInfo', IO_COUNTERS),
        ('ProcessMemoryLimit', ctypes.c_size_t),
        ('JobMemoryLimit', ctypes.c_size_t),
        ('PeakProcessMemoryUsed', ctypes.c_size_t),
        ('PeakJobMemoryUsed', ctypes.c_size_t),
    ]


kernel32 = ctypes.WinDLL('kernel32', use_last_error=True)
kernel32.CreateJobObjectW.restype = wt.HANDLE
kernel32.CreateJobObjectW.argtypes = [ctypes.c_void_p, wt.LPCWSTR]
kernel32.SetInformationJobObject.restype = wt.BOOL
kernel32.SetInformationJobObject.argtypes = [wt.HANDLE, ctypes.c_int, ctypes.c_void_p, wt.DWORD]
kernel32.AssignProcessToJobObject.restype = wt.BOOL
kernel32.AssignProcessToJobObject.argtypes = [wt.HANDLE, wt.HANDLE]
kernel32.QueryInformationJobObject.restype = wt.BOOL
kernel32.QueryInformationJobObject.argtypes = [wt.HANDLE, ctypes.c_int, ctypes.c_void_p, wt.DWORD, ctypes.c_void_p]
kernel32.GetProcessTimes.restype = wt.BOOL
kernel32.GetProcessTimes.argtypes = [wt.HANDLE, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p]


def filetime_to_int(ft_bytes):
    lo, hi = ctypes.cast(ft_bytes, ctypes.POINTER(ctypes.c_uint32 * 2)).contents
    return (int(hi) << 32) | int(lo)


def proc_metrics(handle, hjob):
    """返回 (wall_ms, cpu_ms, peak_mb)。"""
    ct = (ctypes.c_ubyte * 8)()
    et = (ctypes.c_ubyte * 8)()
    kt = (ctypes.c_ubyte * 8)()
    ut = (ctypes.c_ubyte * 8)()
    wall_ms = cpu_ms = -1
    if kernel32.GetProcessTimes(handle, ct, et, kt, ut):
        c = filetime_to_int(ct); e = filetime_to_int(et)
        wall_ms = (e - c) / 10000.0
        cpu_ms = (filetime_to_int(kt) + filetime_to_int(ut)) / 10000.0
    peak_mb = -1.0
    info = JOBOBJECT_EXTENDED_LIMIT_INFORMATION()
    if kernel32.QueryInformationJobObject(hjob, 9, ctypes.byref(info), ctypes.sizeof(info), None):
        peak_mb = info.PeakJobMemoryUsed / (1024.0 * 1024.0)
    return wall_ms, cpu_ms, peak_mb


def make_limited_job(mem_bytes):
    hjob = kernel32.CreateJobObjectW(None, None)
    if not hjob:
        raise OSError('CreateJobObjectW failed')
    info = JOBOBJECT_EXTENDED_LIMIT_INFORMATION()
    info.BasicLimitInformation.LimitFlags = (
        JOB_OBJECT_LIMIT_PROCESS_MEMORY
        | JOB_OBJECT_LIMIT_JOB_MEMORY
        | JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE
    )
    info.ProcessMemoryLimit = mem_bytes
    info.JobMemoryLimit = mem_bytes
    if not kernel32.SetInformationJobObject(hjob, 9, ctypes.byref(info), ctypes.sizeof(info)):
        raise OSError('SetInformationJobObject failed')
    return hjob


def concat_turns(sample_name):
    sdir = os.path.join(SAMPLE_DIR, sample_name)
    names = sorted(f for f in os.listdir(sdir) if f.endswith('.in'))
    parts = []
    for n in names:
        with open(os.path.join(sdir, n), 'r', encoding='utf-8', errors='ignore') as f:
            parts.append(f.read())
    return ''.join(parts)


def compile_solver():
    exe = os.path.join(ROOT, 'solver.exe')
    r = subprocess.run(['g++', '-O2', '-std=c++17', '-o', exe, os.path.join(ROOT, 'solver.cpp')],
                       capture_output=True, text=True)
    if r.returncode != 0:
        print('COMPILE FAILED')
        print(r.stdout)
        print(r.stderr)
        sys.exit(1)
    print('compile ok')
    return exe


def run_interactive(exe, scen_path, tag, timeout_s=15.0, solver_mem_mb=256, judge_mem_mb=512,
                    max_log_mb=16):
    judge = os.path.join(SAMPLE_DIR, 'tpj_win.exe')
    tout_path = os.path.join(WORK_DIR, 'tout_i_%s.txt' % tag)
    jout_log = os.path.join(WORK_DIR, 'judge_stdout_%s.log' % tag)
    jerr_path = os.path.join(WORK_DIR, 'judge_stderr_%s.txt' % tag)
    serr_path = os.path.join(WORK_DIR, 'solver_stderr_%s.txt' % tag)

    hjob_j = make_limited_job(judge_mem_mb * 1024 * 1024)
    hjob_s = make_limited_job(solver_mem_mb * 1024 * 1024)
    jerr = open(jerr_path, 'wb')
    serr = open(serr_path, 'wb')
    jproc = sproc = None
    try:
        jproc = subprocess.Popen([judge, scen_path, tout_path], stdin=subprocess.PIPE,
                                 stdout=subprocess.PIPE, stderr=jerr)
        if not kernel32.AssignProcessToJobObject(hjob_j, int(jproc._handle)):
            raise OSError('assign judge job failed: %d' % ctypes.get_last_error())
        sproc = subprocess.Popen([exe], stdin=subprocess.PIPE,
                                 stdout=subprocess.PIPE, stderr=serr)
        if not kernel32.AssignProcessToJobObject(hjob_s, int(sproc._handle)):
            raise OSError('assign solver job failed: %d' % ctypes.get_last_error())

        jlog_f = open(jout_log, 'wb')
        state = {'jlog_bytes': 0, 'slog_bytes': 0, 'over': False, 'jout_eof': False}

        def pump(src, dst, logf, key):
            try:
                while True:
                    chunk = os.read(src.fileno(), 65536)
                    if not chunk:
                        break
                    if logf is not None and state[key] < max_log_mb * 1024 * 1024:
                        logf.write(chunk)
                        logf.flush()
                        state[key] += len(chunk)
                    dst.write(chunk)
                    dst.flush()
            except Exception:
                pass
            finally:
                try:
                    dst.close()
                except Exception:
                    pass

        t_j2s = threading.Thread(target=pump, args=(jproc.stdout, sproc.stdin, jlog_f, 'jlog_bytes'), daemon=True)
        t_s2j = threading.Thread(target=pump, args=(sproc.stdout, jproc.stdin, None, 'slog_bytes'), daemon=True)
        t_j2s.start()
        t_s2j.start()

        t0 = time.time()
        status = 'ok'
        while True:
            jr = jproc.poll()
            sr = sproc.poll()
            if jr is not None and sr is not None:
                break
            if time.time() - t0 > timeout_s:
                status = 'timeout'
                break
            time.sleep(0.02)
        if status == 'timeout':
            for p in (jproc, sproc):
                try:
                    p.kill()
                except Exception:
                    pass
        # 等待收尾
        try:
            jproc.wait(timeout=2)
        except Exception:
            pass
        try:
            sproc.wait(timeout=2)
        except Exception:
            pass
        jrc = jproc.returncode
        src = sproc.returncode
        sw, sc, sm = proc_metrics(int(sproc._handle), hjob_s)
        jw, jc, jm = proc_metrics(int(jproc._handle), hjob_j)
        report = ''
        if os.path.exists(jerr_path):
            rpt = open(jerr_path, 'rb').read()
            try:
                report = rpt.decode('utf-8')
            except Exception:
                try:
                    report = rpt.decode('gbk')
                except Exception:
                    report = repr(rpt)
        summary = ''
        if os.path.exists(tout_path):
            try:
                summary = open(tout_path, 'r', encoding='utf-8', errors='ignore').read().strip()
            except Exception:
                summary = ''
        print('[%s] status=%s judge_rc=%s solver_rc=%s jlog=%.1fKB solver_wall=%.1fms solver_cpu=%.1fms peak_mem=%.1fMB judge_wall=%.1fms judge_cpu=%.1fms' % (
            tag, status, jrc, src,
            os.path.getsize(jout_log) / 1024.0 if os.path.exists(jout_log) else -1,
            sw, sc, sm, jw, jc))
        print('  report: ' + report.replace('\n', ' ')[:800])
        if summary:
            print('  summary: ' + summary[:400])
    finally:
        for p in (jproc, sproc):
            if p is not None and p.poll() is None:
                try:
                    p.kill()
                except Exception:
                    pass
        kernel32.CloseHandle(hjob_j)
        kernel32.CloseHandle(hjob_s)
        try:
            jerr.close()
            serr.close()
        except Exception:
            pass


def main():
    exe = compile_solver()
    only = sys.argv[1] if len(sys.argv) > 1 else None
    for name in ('sample_01', 'sample_02'):
        if only and only != name:
            continue
        scenario = concat_turns(name)
        scen_path = os.path.join(WORK_DIR, 'scenario_%s.txt' % name)
        with open(scen_path, 'w', encoding='utf-8', newline='\n') as f:
            f.write(scenario)
        run_interactive(exe, scen_path, name)


if __name__ == '__main__':
    main()
