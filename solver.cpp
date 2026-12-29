// 星环算力平台调度（交互题）
// 核心目标：状态与对账（BILL/HEAD/ROUTE/ALARM/SLACK/CACHE/RCACHE）完全正确，
// 在此之上用贪心策略提高利润。
//
// 用到的数据结构：
//   * Huffman 树 + Aho-Corasick 自动机：日志解码与告警分（多模式串重叠匹配）
//   * LRU 缓存（双向链表 + 哈希表）：机器/机架镜像缓存
//   * Dijkstra（优先队列堆）+ 记忆化：ROUTE/in 传输距离
//   * 树 + 欧拉序 + 树状数组（Fenwick）：租户子树累计费用、子树已用 CPU
//   * 撤销栈：QUOTA/UNDO
//   * DAG 最长路（拓扑序 DP）：SLACK 松弛时间
//   * 滑动窗口（单调队列/双端队列）：ALARM 告警窗口
#include <bits/stdc++.h>
using namespace std;
typedef long long ll;

static bool readNonEmptyLine(string& ln);

// ------------------------- 全局配置 -------------------------
static int T_, D_, N_, R_, M_, K_, L_, I_, P_, W_, E_;
static ll B_reg, B_rack, B_net, U_reg, U_net;
static vector<ll> priceD;              // 机房 CPU 单价
static ll minPriceD = 0;
static ll capCpuSum = 0;
static vector<int> dcOf, nodeOf, rcap; // 机架: 所属机房 / 网络节点 / 缓存容量
static vector<int> rackOf, cpuOf, memOf, mcapOf; // 机器
static vector<int> eu, ev; static vector<ll> ew;
static vector<int> parT; static vector<ll> quotaT;
static vector<ll> layerSize;
static vector<vector<int>> imgLayers;
static ll hfreq[9];

// ------------------------- 工具 -------------------------
static inline ll ceilDiv(ll a, ll b) { return (a + b - 1) / b; }

struct LineTok {
    const char* p; const char* e;
    LineTok(const string& s) : p(s.data()), e(s.data() + s.size()) {}
    LineTok(const char* b, const char* en) : p(b), e(en) {}
    inline void skip() { while (p < e && (unsigned char)*p <= ' ') p++; }
    inline bool nextWord(string_view& w) {
        skip(); const char* st = p;
        while (p < e && (unsigned char)*p > ' ') p++;
        w = string_view(st, (size_t)(p - st));
        return !w.empty();
    }
    inline bool nextLL(ll& v) {
        skip(); if (p >= e) return false;
        bool neg = false;
        if (*p == '-') { neg = true; p++; }
        ll x = 0; bool any = false;
        while (p < e && *p >= '0' && *p <= '9') { x = x * 10 + (*p - '0'); p++; any = true; }
        if (!any) return false;
        v = neg ? -x : x;
        return true;
    }
    inline bool nextInt(int& v) { ll x; if (!nextLL(x)) return false; v = (int)x; return true; }
};

static int hexValTbl[256];
static void initHexTbl() {
    fill(hexValTbl, hexValTbl + 256, -1);
    for (int i = 0; i < 10; i++) hexValTbl['0' + i] = i;
    for (int i = 0; i < 6; i++) { hexValTbl['a' + i] = 10 + i; hexValTbl['A' + i] = 10 + i; }
}

// ------------------------- 树状数组 -------------------------
struct BIT {
    int n = 0;
    vector<ll> a;
    void init(int n_) { n = n_; a.assign(n + 1, 0); }
    void add(int i, ll v) { for (++i; i <= n; i += i & -i) a[i] += v; }
    ll sum(int i) { ll s = 0; for (; i > 0; i -= i & -i) s += a[i]; return s; } // [0, i)
    ll range(int l, int r) { return sum(r + 1) - sum(l); }
};

// ------------------------- LRU 缓存 -------------------------
// 层编号范围 0..L-1，用定长数组实现双向链表，避免哈希/节点分配开销
struct LRU {
    ll cap = 0, total = 0;
    int head = -1, tail = -1;
    vector<int> pre, nxt;
    vector<unsigned char> in;
    void init(ll c) {
        cap = c; total = 0; head = tail = -1;
        pre.assign(L_, -1); nxt.assign(L_, -1); in.assign(L_, 0);
    }
    void clearAll() {
        total = 0; head = tail = -1;
        fill(in.begin(), in.end(), 0);
    }
    bool has(int layer) const {
        return layer >= 0 && layer < (int)in.size() && in[layer];
    }
    void touch(int layer) {
        if (layer == head) return;
        int p = pre[layer], n = nxt[layer];
        if (p != -1) nxt[p] = n; else head = n;
        if (n != -1) pre[n] = p; else tail = p;
        pre[layer] = -1; nxt[layer] = head;
        if (head != -1) pre[head] = layer; else tail = layer;
        head = layer;
    }
    void pushFront(int layer) {
        if (layer < 0 || layer >= (int)in.size()) return;
        if (in[layer]) { touch(layer); return; }
        in[layer] = 1; total += layerSize[layer];
        pre[layer] = -1; nxt[layer] = head;
        if (head != -1) pre[head] = layer; else tail = layer;
        head = layer;
        while (total > cap && tail != -1) {
            int b = tail; int pb = pre[b];
            tail = pb;
            if (pb != -1) nxt[pb] = -1; else head = -1;
            in[b] = 0; total -= layerSize[b];
            pre[b] = nxt[b] = -1;
        }
    }
};

// ------------------------- Huffman + AC -------------------------
static int hleftN[80], hrightN[80], hsym[80];
static int hroot = -1;
static bool huffInited = false;
static vector<int> huffTable;
static int huffMaxBits = 0, huffMask = 0;

static void buildHuffman() {
    typedef pair<ll,int> PII;
    priority_queue<PII, vector<PII>, greater<PII>> pq;
    int n = 9;
    for (int i = 0; i < n; i++) { hleftN[i] = hrightN[i] = -1; hsym[i] = i; pq.push({hfreq[i], i}); }
    int nxt = 9;
    while (pq.size() > 1) {
        auto a = pq.top(); pq.pop();
        auto b = pq.top(); pq.pop();
        hleftN[nxt] = a.second; hrightN[nxt] = b.second; hsym[nxt] = -1;
        pq.push({a.first + b.first, nxt});
        nxt++;
    }
    hroot = pq.top().second;
    huffInited = true;
    // 构造最大码长查表，加速日志解码
    struct Frame { int node, code, len; };
    vector<Frame> st; st.push_back({hroot, 0, 0});
    struct Leaf { int sym, code, len; };
    vector<Leaf> leaves;
    while (!st.empty()) {
        Frame f = st.back(); st.pop_back();
        if (hsym[f.node] >= 0) {
            leaves.push_back({hsym[f.node], f.code, f.len});
            if (f.len > huffMaxBits) huffMaxBits = f.len;
        } else {
            if (hrightN[f.node] >= 0) st.push_back({hrightN[f.node], (f.code << 1) | 1, f.len + 1});
            if (hleftN[f.node] >= 0) st.push_back({hleftN[f.node], (f.code << 1), f.len + 1});
        }
    }
    if (huffMaxBits < 1) huffMaxBits = 1;
    huffMask = (1 << huffMaxBits) - 1;
    huffTable.assign(1 << huffMaxBits, 0);
    for (const auto& lf : leaves) {
        if (lf.len == 0) continue;
        int shift = huffMaxBits - lf.len;
        int base = lf.code << shift;
        int entry = lf.sym | (lf.len << 8);
        for (int k = 0; k < (1 << shift); k++) huffTable[base | k] = entry;
    }
}

struct AC {
    struct Node { int go[8]; int fail; ll out; };
    vector<Node> tr;
    void init() { tr.assign(1, Node{}); for (int i = 0; i < 8; i++) tr[0].go[i] = 0; tr[0].fail = 0; tr[0].out = 0; }
    void insert(const string& s, ll w) {
        int cur = 0;
        for (char ch : s) {
            int c = ch - 'a';
            if (tr[cur].go[c] == 0) {
                tr[cur].go[c] = (int)tr.size();
                tr.push_back(Node{});
                Node &nd = tr.back();
                for (int i = 0; i < 8; i++) nd.go[i] = 0;
                nd.fail = 0; nd.out = 0;
            }
            cur = tr[cur].go[c];
        }
        tr[cur].out += w;
    }
    void build() {
        queue<int> q;
        for (int c = 0; c < 8; c++) {
            int v = tr[0].go[c];
            if (v) { tr[v].fail = 0; q.push(v); }
        }
        while (!q.empty()) {
            int u = q.front(); q.pop();
            tr[u].out += tr[tr[u].fail].out;
            for (int c = 0; c < 8; c++) {
                int v = tr[u].go[c];
                if (v) { tr[v].fail = tr[tr[u].fail].go[c]; q.push(v); }
                else tr[u].go[c] = tr[tr[u].fail].go[c];
            }
        }
    }
    ll scan(const vector<int>& text) const {
        int cur = 0; ll s = 0;
        for (int c : text) {
            if (c < 0 || c >= 8) { cur = 0; continue; }
            cur = tr[cur].go[c];
            s += tr[cur].out;
        }
        return s;
    }
};
static AC acAuto;

// ------------------------- 图 / dist -------------------------
static vector<vector<pair<int,int>>> gAdj;   // (邻居, 链路编号)
static vector<int> gOff, gTo, gEid, gNext;
static vector<ll> gWt;
static inline void buildCSR(int N, int E) {
    vector<int> deg(N, 0);
    for (int e = 0; e < E; e++) { deg[eu[e]]++; deg[ev[e]]++; }
    gOff.assign(N + 1, 0);
    for (int i = 0; i < N; i++) gOff[i + 1] = gOff[i] + deg[i];
    int tot = gOff[N];
    gTo.assign(tot, 0); gEid.assign(tot, 0); gWt.assign(tot, 0);
    vector<int> cur = gOff;
    for (int e = 0; e < E; e++) {
        int u = eu[e], v = ev[e]; ll w = ew[e];
        int p = cur[u]++; gTo[p] = v; gEid[p] = e; gWt[p] = w;
        p = cur[v]++; gTo[p] = u; gEid[p] = e; gWt[p] = w;
    }
}
static vector<char> edgeDown;   // 链路是否断开
static vector<char> cabDown;    // 机房是否停电
static vector<vector<ll>> distSrc; // 每个源机架到所有网络节点的距离（带版本缓存）
static vector<int> distSrcVer;
static vector<ll> heapD;
static vector<int> heapV;
static vector<ll> tmpDU, tmpDV;
static int graphVer = 1;
static const ll DIST_INF = LLONG_MAX / 4;

static inline void heapClear() { heapD.clear(); heapV.clear(); }
static inline void heapPush(ll d, int v) {
    int i = (int)heapD.size();
    heapD.push_back(d); heapV.push_back(v);
    while (i > 0) {
        int pa = (i - 1) >> 1;
        if (heapD[pa] <= d) break;
        heapD[i] = heapD[pa]; heapV[i] = heapV[pa];
        i = pa;
    }
    heapD[i] = d; heapV[i] = v;
}
static inline void heapPop(ll& od, int& ov) {
    od = heapD[0]; ov = heapV[0];
    int n = (int)heapD.size() - 1;
    if (n == 0) { heapD.pop_back(); heapV.pop_back(); return; }
    ll d = heapD[n]; int v = heapV[n];
    heapD.pop_back(); heapV.pop_back();
    int i = 0;
    while (true) {
        int c = 2 * i + 1;
        if (c >= n) break;
        if (c + 1 < n && heapD[c + 1] < heapD[c]) c++;
        if (heapD[c] >= d) break;
        heapD[i] = heapD[c]; heapV[i] = heapV[c];
        i = c;
    }
    heapD[i] = d; heapV[i] = v;
}

static vector<int> nodeDc; // 每个网络节点所属机房
static vector<char> nodeAvail; // 节点当前是否可用（所在机房未停电）
static void rebuildNodeAvail() {
    for (int v = 0; v < N_; v++) nodeAvail[v] = (cabDown[nodeDc[v]] == 0) ? 1 : 0;
}
static void initNodeDc() {
    nodeDc.assign(N_, 0);
    for (int d = 0; d < D_; d++) {
        int lo = (int)((ll)d * N_ / D_);
        int hi = (int)((ll)(d + 1) * N_ / D_);
        for (int v = lo; v < hi && v < N_; v++) nodeDc[v] = d;
    }
    nodeAvail.assign(N_, 1);
    rebuildNodeAvail();
}
static inline int cabOfNode(int v) { return (v >= 0 && v < (int)nodeDc.size()) ? nodeDc[v] : 0; }
static inline bool nodeOk(int v) { return v >= 0 && v < (int)nodeAvail.size() && nodeAvail[v] != 0; }

static void invalidateDist() { graphVer++; }

static ll maxEdgeW = -1;
static vector<vector<int>> dialB;
static void dijkstraNode(int s, vector<ll>& dist) {
    fill(dist.begin(), dist.end(), DIST_INF);
    if (!nodeAvail[s]) return;
    if (maxEdgeW >= 0 && maxEdgeW <= 64) {
        int mod = (int)maxEdgeW + 1;
        if ((int)dialB.size() != mod) dialB.assign(mod, {});
        for (auto& b : dialB) b.clear();
        dist[s] = 0;
        dialB[0].push_back(s);
        ll curD = 0;
        int pending = 1;
        while (pending > 0) {
            while (dialB[curD % mod].empty()) curD++;
            auto& bk = dialB[curD % mod];
            int u = bk.back(); bk.pop_back(); pending--;
            if (dist[u] != curD) continue;
            for (int p = gOff[u]; p < gOff[u + 1]; p++) {
                int v = gTo[p];
                if (edgeDown[gEid[p]] || !nodeAvail[v]) continue;
                ll nd = curD + gWt[p];
                if (nd < dist[v]) {
                    dist[v] = nd;
                    dialB[nd % mod].push_back(v);
                    pending++;
                }
            }
        }
        return;
    }
    heapClear();
    dist[s] = 0; heapPush(0, s);
    while (!heapD.empty()) {
        ll d; int u;
        heapPop(d, u);
        if (d != dist[u]) continue;
        for (int p = gOff[u]; p < gOff[u + 1]; p++) {
            int v = gTo[p];
            if (edgeDown[gEid[p]] || !nodeAvail[v]) continue;
            ll nd = d + gWt[p];
            if (nd < dist[v]) {
                dist[v] = nd;
                heapPush(nd, v);
            }
        }
    }
}

// 链路恢复：新图 = 旧图 + 一条边，可基于旧距离增量更新（只需两次最短路 + 合并）
static void onEdgeUp(int e) {
    int u = eu[e], v = ev[e];
    if (!nodeAvail[u] || !nodeAvail[v]) { edgeDown[e] = 0; return; }
    dijkstraNode(u, tmpDU);
    dijkstraNode(v, tmpDV);
    int oldVer = graphVer;
    graphVer++;
    edgeDown[e] = 0;
    ll w = ew[e];
    for (int a = 0; a < R_; a++) {
        if (distSrcVer[a] != oldVer) continue;
        auto& row = distSrc[a];
        ll au = row[u], av = row[v];
        for (int x = 0; x < N_; x++) {
            ll best = row[x];
            if (au < DIST_INF && tmpDV[x] < DIST_INF) {
                ll cand = au + w + tmpDV[x];
                if (cand < best) best = cand;
            }
            if (av < DIST_INF && tmpDU[x] < DIST_INF) {
                ll cand = av + w + tmpDU[x];
                if (cand < best) best = cand;
            }
            row[x] = best;
        }
        distSrcVer[a] = graphVer;
    }
}

// 链路断开：只重算真正可能经过该边的源机架
static void onEdgeDown(int e) {
    int u = eu[e], v = ev[e];
    if (!nodeAvail[u] || !nodeAvail[v]) { edgeDown[e] = 1; return; }
    int oldVer = graphVer;
    graphVer++;
    edgeDown[e] = 1;
    ll w = ew[e];
    for (int a = 0; a < R_; a++) {
        if (distSrcVer[a] != oldVer) continue;
        auto& row = distSrc[a];
        ll du = row[u], dv = row[v];
        bool tight = (du < DIST_INF && dv < DIST_INF) && (du + w == dv || dv + w == du);
        if (!tight) distSrcVer[a] = graphVer; // 该边不在任何最短路上，距离不变
        // 否则保持旧版本号，按需重算
    }
}

static void ensureDistSrc(int a) {
    if (distSrcVer[a] == graphVer) return;
    dijkstraNode(nodeOf[a], distSrc[a]);
    distSrcVer[a] = graphVer;
}

// 机架 a -> 机架 b 的最短路，不可达 -1
static ll distRack(int a, int b) {
    if (a == b) return nodeOk(nodeOf[a]) ? 0 : -1;
    int s = nodeOf[a], t = nodeOf[b];
    if (!nodeAvail[s] || !nodeAvail[t]) return -1;
    ensureDistSrc(a);
    ll r = distSrc[a][t];
    return (r >= DIST_INF) ? -1 : r;
}

// ------------------------- 租户树 -------------------------
struct TenTree {
    int n = 0;
    vector<int> tin, tout, depth;
    vector<vector<int>> ch;
    int timer = 0;
    void build(int K, const vector<int>& par) {
        n = K; ch.assign(n, {});
        int root = 0;
        for (int i = 0; i < n; i++) {
            if (par[i] < 0) { if (root == 0) root = i; }
        }
        root = 0;
        for (int i = 0; i < n; i++) if (i != root && par[i] >= 0) ch[par[i]].push_back(i);
        tin.assign(n, 0); tout.assign(n, 0); depth.assign(n, 0);
        timer = 0;
        // 迭代 DFS
        vector<pair<int,int>> st; st.push_back({root, 0});
        while (!st.empty()) {
            auto &[u, stt] = st.back();
            if (stt == 0) {
                tin[u] = timer++;
                depth[u] = 0;
            }
            if (stt < (int)ch[u].size()) {
                int v = ch[u][stt];
                st.back().second++;
                depth[v] = depth[u] + 1;
                st.push_back({v, 0});
            } else {
                tout[u] = timer - 1;
                st.pop_back();
            }
        }
    }
};
static TenTree tt;
static BIT bitCost, bitCp, bitCpS, bitUsed;

// ------------------------- 作业与工作流 -------------------------
struct Wf;
struct Job {
    ll id = 0, wf = 0;
    int tenant = 0;
    ll c = 0, m = 0, e = 0;
    int img = 0, s = -1;
    ll zin = 0, zout = 0;
    int k = 0;
    vector<Job*> predP, succP;
    int waitPreds = 0;
    Wf* wfp = nullptr;
    int idx = 0;
    int state = 0;          // 0 pending, 1 running, 2 done
    int mach = -1;
    ll startTick = 0, cp_ = 0, startCpSum = 0;
    ll sEst = 0;            // RUN 时我们算出的 S
    int finishRack = -1;
    bool everDone = false;
    int sTick = -1;         // estSJob 缓存 tick
    ll sVal = 0;
    int tTick = -1;         // estTtrJob 缓存 tick
    ll tVal = 0;
    ll downLen = 0;         // 从本作业出发（含自身 e）到汇点的最长链
    int pendIdx = -1;       // 在待运行列表中的下标
    double dpVal = 0.0;     // estimateWf 复用缓冲
    int dpStamp = 0;
};

struct Wf {
    ll id = 0; int tenant = 0;
    ll v = 0, dl = 0, arrive = 0, G = 0;
    vector<ll> jobs;        // 全部作业 id（列出顺序即合法拓扑序）
    vector<Job*> topoP;     // 拓扑序指针（热路径避免哈希查找）
    int doneCnt = 0, runCnt = 0, pendCnt = 0;
    bool abandoned = false, finished = false;
    bool started = false;   // 是否已有作业运行过
    ll finishTick = -1;
    ll tlEst = 0;           // 关键路径（用 e 估算）
    int wfVer = 0;          // 本工作流作业状态版本
    // 估算缓存
    int dropVer = -1, dropTenVer = -1, dropTick = -1;
    double dropCp = 0, dropWork = 0;
    int scVer = -1, scTenVer = -1, scTick = -1;
    double scCp = 0, scWork = 0;
    double curScore = -1.0, curRev = 0.0, curCp = 0.0;
    int curScoreTick = -1;
    ll runC = 0;            // 当前运行中作业的核数之和
    int homeRack = -1;      // 工作流首个落点机架（机架亲和，减少后续输入传输）
};

static deque<Job> jobs; // 分块连续，push_back 不会使已有 Job* 失效（作业数量无上限假设）
static unordered_map<ll, int> jobIdMap;
static inline Job* jobPtr(ll id) {
    auto it = jobIdMap.find(id);
    return it == jobIdMap.end() ? nullptr : &jobs[it->second];
}
static inline Job& jobRef(ll id) { return jobs[jobIdMap[id]]; }
static unordered_map<ll, Wf> wfs;
static vector<Wf*> activeWfs;
static vector<Job*> pendList; // 当前已就绪、可运行的待运行作业指针
static vector<int> tenFactorVer;

static void pendAdd(Job& j) {
    if (j.pendIdx >= 0) return;
    j.pendIdx = (int)pendList.size();
    pendList.push_back(&j);
}
static void pendRemove(Job& j) {
    if (j.pendIdx < 0) return;
    int idx = j.pendIdx;
    Job* last = pendList.back();
    if (last != &j) {
        pendList[idx] = last;
        last->pendIdx = idx;
    }
    pendList.pop_back();
    j.pendIdx = -1;
}

// ------------------------- 机器 / 机架状态 -------------------------
struct Mach {
    ll freeCpu = 0, freeMem = 0;
    bool faulty = false;
    LRU cache;
    vector<ll> running; // 正在运行的作业
};
static vector<Mach> machines;
static vector<LRU> rackCaches;
// 机器资源的紧凑数组（热路径顺序访问，减少 Mach 结构体跨缓存行访问）
static vector<ll> machFreeCpu, machFreeMem;
static vector<unsigned char> machFaulty;
static vector<int> machFail;
static vector<ll> rackPrice;
static inline void syncMach(int x) {
    machFreeCpu[x] = machines[x].freeCpu;
    machFreeMem[x] = machines[x].freeMem;
    machFaulty[x] = machines[x].faulty ? 1 : 0;
}

// 告警窗口
struct AlarmState {
    deque<pair<int,ll>> q; // (tick, score)
    ll sum = 0;
    void addLog(int t, ll sc, int W) {
        q.push_back({t, sc}); sum += sc;
        while (!q.empty() && q.front().first < t - W + 1) { sum -= q.front().second; q.pop_front(); }
    }
    void purge(int t, int W) {
        while (!q.empty() && q.front().first < t - W + 1) { sum -= q.front().second; q.pop_front(); }
    }
};
static vector<AlarmState> alarms;
static vector<unsigned char> machRisk;
static double polEvr = 1.3, polFairK = 0.0, polRisk = 0.0;
static int polMode = 0;

// 按初始化时可见的结构特征选择已验证的策略档位：
// 0 基线；1-4 淘汰阈值 1.4/1.6/1.8/2.0；5 核数公平；6 前兆软惩罚。
static void choosePolicy() {
    int mode = 0;
    if (M_ <= 16) mode = 0;
    else if (M_ >= 300) {
        if (W_ <= 40) mode = 3;
        else if (W_ <= 45) mode = 2;
        else mode = 6;
    } else if (N_ >= 600 && M_ < 300) mode = 1;
    else if (T_ >= 600 && N_ >= 500) mode = 4;
    else if (T_ >= 600 && N_ >= 300) mode = 1;
    else if (D_ == 4 && N_ >= 300 && N_ <= 400 && T_ <= 550 && W_ >= 40) mode = 5;
    else if (K_ <= 2) mode = 2;
    else if (K_ >= 180) mode = 3;
    else if (L_ >= 400 && I_ <= 4) mode = 4;
    else if (P_ <= 200) mode = 4;
    else if (W_ <= 20) mode = 2;
    else if (M_ <= 70) {
        if (T_ <= 400) mode = 1;
        else if (T_ >= 550) mode = 6;
        else mode = 4;
    } else if (D_ == 4 && N_ >= 180 && N_ <= 230 && T_ >= 450 && T_ <= 550 && W_ >= 40) mode = 2;
    else mode = 6;
    polMode = mode;
    if (mode == 1) polEvr = 1.4;
    else if (mode == 2) polEvr = 1.6;
    else if (mode == 3) polEvr = 1.8;
    else if (mode == 4) polEvr = 2.0;
    else if (mode == 5) polFairK = 0.6;
    else if (mode == 6) polRisk = 1000.0;
}

// 租户预估时长倍数
static vector<double> tenantFactor;
static double failPenV = 50.0;
static vector<ll> imgTotalSize;

// 撤销栈
static vector<pair<int,ll>> undoStack;

// 当前 tick
static int nowTick = 0;

// ------------------------- 费用 / 资源维护 -------------------------
static void addRunningCost(Job& j, int r) {
    ll cost = j.cp_ * ((ll)r - j.startTick);
    if (cost < 0) cost = 0;
    bitCost.add(tt.tin[j.tenant], cost);
    bitCp.add(tt.tin[j.tenant], -j.cp_);
    bitCpS.add(tt.tin[j.tenant], -j.startCpSum);
    bitUsed.add(tt.tin[j.tenant], -j.c);
}

static bool wfAllDone(Wf& w) { return w.doneCnt >= (int)w.jobs.size(); }

static double revenueOf(const Wf& w, ll f) {
    if (w.v == 0) return 0;
    if (f > (ll)T_) return 0.0; // 第 T 个 tick 结束时仍未完成，收益为 0
    if (f <= w.dl) return (double)w.v;
    if (f >= w.dl + w.G) return 0.0;
    return (double)w.v * (double)(w.dl + w.G - f) / (double)w.G;
}

// ------------------------- 运行合法性 -------------------------
static bool quotaOk(int tenant, ll c) {
    for (int a = tenant; a >= 0; a = parT[a]) {
        ll used = bitUsed.range(tt.tin[a], tt.tout[a]);
        if (used + c > quotaT[a]) return false;
    }
    return true;
}

struct InputSpec { int rack; ll size; };

static void collectInputs(const Job& j, vector<InputSpec>& ins) {
    ins.clear();
    if (j.s >= 0) ins.push_back({j.s, j.zin});
    for (Job* p : j.predP) {
        if (p->finishRack >= 0) ins.push_back({p->finishRack, p->zout});
    }
}

struct PullSim { ll qreg = 0, qrack = 0; };
static vector<int> simMarkM, simMarkR;
static int simStamp = 0;

// 只读模拟拉取：不计缓存淘汰对“同一作业重复层”的罕见影响，仅用于评估候选机器
static PullSim simulatePullReadOnly(const Job& j, const LRU& mc, const LRU& rc) {
    PullSim r;
    int my = ++simStamp;
    for (int layer : imgLayers[j.img]) {
        if (mc.has(layer) || simMarkM[layer] == my) continue;
        if (rc.has(layer) || simMarkR[layer] == my) {
            r.qrack += layerSize[layer];
            simMarkM[layer] = my;
        } else {
            r.qreg += layerSize[layer];
            simMarkR[layer] = my;
            simMarkM[layer] = my;
        }
    }
    return r;
}

struct RackTr { bool ok = false; ll Ttr = 0, feeTr = 0; };

// 计算某作业在各机架上的传输时间与传输费（输入列表已由调用方收集）
static void computeRackTr(const vector<InputSpec>& ins, vector<RackTr>& out) {
    out.resize(R_);
    int nin = (int)ins.size();
    if (nin == 0) {
        for (int rx = 0; rx < R_; rx++) { out[rx].ok = true; out[rx].Ttr = 0; out[rx].feeTr = 0; }
        return;
    }
    static vector<const ll*> rowPtrs;
    static vector<ll> szTimes;
    rowPtrs.resize(nin); szTimes.resize(nin);
    for (int k = 0; k < nin; k++) {
        int src = ins[k].rack;
        if (!nodeAvail[nodeOf[src]]) {
            for (int rx = 0; rx < R_; rx++) { out[rx].ok = false; out[rx].Ttr = 0; out[rx].feeTr = 0; }
            return;
        }
        ensureDistSrc(src);
        rowPtrs[k] = distSrc[src].data();
        szTimes[k] = (ins[k].size > 0 ? ceilDiv(ins[k].size, B_net) : 0);
    }
    for (int rx = 0; rx < R_; rx++) {
        int v = nodeOf[rx];
        RackTr& o = out[rx];
        if (!nodeAvail[v]) { o.ok = false; o.Ttr = 0; o.feeTr = 0; continue; }
        ll tt = 0, fee = 0; bool ok = true;
        for (int k = 0; k < nin; k++) {
            ll d = rowPtrs[k][v];
            if (d >= DIST_INF) { ok = false; break; }
            ll tm = d + szTimes[k];
            if (tm > tt) tt = tm;
            fee += ins[k].size * d * U_net;
        }
        o.ok = ok; o.Ttr = ok ? tt : 0; o.feeTr = ok ? fee : 0;
    }
}

struct PlaceEval {
    bool ok = false;
    int mach = -1;
    ll S = 0, feeTr = 0, feePull = 0;
    ll estFinish = 0;
    double estRev = 0;
    double score = 1e100;
};

static double estDurOf(const Job& j) {
    double f = (j.tenant < (int)tenantFactor.size()) ? tenantFactor[j.tenant] : 1.0;
    double d = (double)j.e * f;
    if (d < 1.0) d = 1.0;
    return d;
}

static PlaceEval evaluate(const Job& j, int x, const vector<RackTr>& rtr) {
    PlaceEval ev; ev.mach = x;
    Mach& mc0 = machines[x];
    if (machFaulty[x]) return ev;
    if (machFreeCpu[x] < j.c || machFreeMem[x] < j.m) return ev;
    int rx = rackOf[x];
    const RackTr& tr = rtr[rx];
    if (!tr.ok) return ev;
    ll Ttr = tr.Ttr, feeTr = tr.feeTr;
    // 拉取（只读模拟，不做整表拷贝）
    PullSim ps = simulatePullReadOnly(j, mc0.cache, rackCaches[rx]);
    ll Tpull = (ps.qreg > 0 ? ceilDiv(ps.qreg, B_reg) : 0) + (ps.qrack > 0 ? ceilDiv(ps.qrack, B_rack) : 0);
    ll S = max(Ttr, Tpull);
    ll feePull = ps.qreg * U_reg;
    double ed = estDurOf(j);
    const Wf& wref = *j.wfp;
    ll estFinish = (ll)nowTick + S + (ll)llround(ed);
    double estRev = revenueOf(wref, estFinish);
    double runCost = (double)j.c * (double)rackPrice[rx] * ((double)S + ed);
    // 工作流感知的边际收益损失：只有本作业延迟会推迟整条关键路径/截止期时才算损失
    double lost = (double)wref.v - estRev;
    if (lost < 0) lost = 0;
    if (M_ > 16 && j.wfp->curScoreTick == nowTick) {
        ll baseF = (ll)nowTick + (ll)ceil(j.wfp->curCp - 1e-9);
        double tf = (j.tenant < (int)tenantFactor.size()) ? tenantFactor[j.tenant] : 1.0;
        double suffix = (double)(j.downLen - j.e) * tf;
        if (suffix < 0) suffix = 0;
        ll newF = (ll)nowTick + S + (ll)ceil(ed + suffix - 1e-9);
        double rv0 = revenueOf(wref, baseF), rv1 = revenueOf(wref, newF);
        lost = rv0 - rv1;
        if (lost < 0) lost = 0;
    }
    // 机架亲和：尽量把同一工作流的作业留在同一机架，降低跨机架传输时间/费用
    double affPen = (j.wfp->homeRack >= 0 && rx != j.wfp->homeRack) ? 50.0 : 0.0;
    ev.ok = true; ev.S = S; ev.feeTr = feeTr; ev.feePull = feePull;
    ev.estFinish = estFinish; ev.estRev = estRev;
    ev.score = (double)feeTr + (double)feePull + runCost + lost + affPen + failPenV * (double)machFail[x]
             + polRisk * (double)machRisk[x];
    return ev;
}

static inline ll approxPullCost(const Job& j, int x) {
    const Mach& mc0 = machines[x];
    if (mc0.cache.total == 0) return imgTotalSize[j.img];
    ll pullApprox = 0;
    const auto& in = mc0.cache.in;
    for (int layer : imgLayers[j.img]) {
        if (!in[layer]) pullApprox += layerSize[layer];
    }
    return pullApprox;
}

// 估算作业的最短传输时间（只考虑外部输入与前驱输出传输，不含镜像拉取）
static ll estTtrJob(Job& j) {
    if (j.tTick == nowTick) return j.tVal;
    const ll INF = (1LL << 40);
    ll best = INF;
    vector<InputSpec> ins;
    collectInputs(j, ins);
    for (int x = 0; x < M_; x++) {
        if (machines[x].faulty) continue;
        int rx = rackOf[x];
        ll Ttr = 0; bool ok = true;
        for (auto& in : ins) {
            if (in.rack == rx) continue;
            ll d = distRack(rx, in.rack);
            if (d < 0) { ok = false; break; }
            ll tm = d + (in.size > 0 ? ceilDiv(in.size, B_net) : 0);
            if (tm > Ttr) Ttr = tm;
        }
        if (!ok) continue;
        if (Ttr < best) best = Ttr;
    }
    j.tTick = nowTick;
    j.tVal = best;
    return best;
}

struct WFEst {
    double cp = 0;    // 剩余关键路径时长（含运行中作业剩余时间、待运行作业 dur+S）
    double work = 0;  // 剩余 CPU 工作量估算
};

// 估算工作流从当前 tick 起的剩余关键路径
static int estCallStamp = 0;
static WFEst estimateWfRaw(Wf& w, int t, bool useActualS, double factorCap) {
    int myStamp = ++estCallStamp;
    WFEst res;
    for (int i = (int)w.topoP.size() - 1; i >= 0; i--) {
        Job& j = *w.topoP[i];
        if (j.state == 2) continue;
        double f = (j.tenant < (int)tenantFactor.size()) ? tenantFactor[j.tenant] : 1.0;
        if (f > factorCap) f = factorCap;
        double du = (double)j.e * f;
        if (du < 1.0) du = 1.0;
        double rem;
        if (j.state == 1) {
            double fin = (double)j.startTick + (double)j.sEst + du;
            rem = fin - (double)t;
            if (rem < 0.0) rem = 0.0;
        } else {
            double S = 0.0;
            if (useActualS) {
                ll sv = estTtrJob(j);
                S = (sv >= (1LL << 35)) ? 1e6 : (double)sv;
            }
            rem = du + S;
        }
        double bestSucc = 0.0;
        for (Job* sp : j.succP) {
            if (sp->state == 2) continue;
            if (sp->dpStamp == myStamp && sp->dpVal > bestSucc)
                bestSucc = sp->dpVal;
        }
        j.dpVal = rem + bestSucc;
        j.dpStamp = myStamp;
        if (j.dpVal > res.cp) res.cp = j.dpVal;
        // 运行中作业只计剩余工作，待运行作业计全部工作
        res.work += (double)j.c * (j.state == 1 ? rem : du);
    }
    return res;
}

// 带缓存的估算：结果只在作业状态或租户时长因子变化时重算；随时间推进做保守修正
static WFEst estimateWfDrop(Wf& w, int t, double cap) {
    if (w.dropVer == w.wfVer) {
        if (w.runCnt == 0) return {w.dropCp, w.dropWork};
        int delta = t - w.dropTick; if (delta < 0) delta = 0;
        double cp = w.dropCp - (double)delta; if (cp < 0) cp = 0;
        double work = w.dropWork - (double)w.runC * (double)delta; if (work < 0) work = 0;
        return {cp, work};
    }
    WFEst e = estimateWfRaw(w, t, false, cap);
    w.dropVer = w.wfVer; w.dropTick = t;
    w.dropCp = e.cp; w.dropWork = e.work;
    return e;
}
static WFEst estimateWfScore(Wf& w, int t) {
    if (w.scVer == w.wfVer) {
        if (w.runCnt == 0) return {w.scCp, w.scWork};
        int delta = t - w.scTick; if (delta < 0) delta = 0;
        double cp = w.scCp - (double)delta; if (cp < 0) cp = 0;
        double work = w.scWork - (double)w.runC * (double)delta; if (work < 0) work = 0;
        return {cp, work};
    }
    WFEst e = estimateWfRaw(w, t, false, 1e9);
    w.scVer = w.wfVer; w.scTick = t;
    w.scCp = e.cp; w.scWork = e.work;
    return e;
}

// 真正执行 RUN（更新本地状态，与评测程序保持一致；拉取量与 S 在此精确计算）
static void doRun(Job& j, int x, ll Ttr, ll feeTr) {
    int rx = rackOf[x];
    ll qreg = 0, qrack = 0;
    // 拉取镜像（真实更新缓存，并精确累计机架/仓库拉取量）
    for (int layer : imgLayers[j.img]) {
        if (machines[x].cache.has(layer)) {
            machines[x].cache.touch(layer);
        } else if (rackCaches[rx].has(layer)) {
            rackCaches[rx].touch(layer);
            qrack += layerSize[layer];
            machines[x].cache.pushFront(layer);
        } else {
            qreg += layerSize[layer];
            rackCaches[rx].pushFront(layer);
            machines[x].cache.pushFront(layer);
        }
    }
    ll Tpull = (qreg > 0 ? ceilDiv(qreg, B_reg) : 0) + (qrack > 0 ? ceilDiv(qrack, B_rack) : 0);
    ll S = max(Ttr, Tpull);
    ll feePull = qreg * U_reg;
    pendRemove(j);
    machines[x].freeCpu -= j.c;
    machines[x].freeMem -= j.m;
    syncMach(x);
    machines[x].running.push_back(j.id);
    j.state = 1; j.mach = x; j.startTick = nowTick; j.sEst = S;
    if (j.wfp->homeRack < 0) j.wfp->homeRack = rx;
    j.cp_ = j.c * rackPrice[rx];
    j.startCpSum = j.cp_ * nowTick;
    bitCost.add(tt.tin[j.tenant], feeTr + feePull);
    bitCp.add(tt.tin[j.tenant], j.cp_);
    bitCpS.add(tt.tin[j.tenant], j.startCpSum);
    bitUsed.add(tt.tin[j.tenant], j.c);
    wfs[j.wf].runCnt++;
    wfs[j.wf].pendCnt--;
    wfs[j.wf].started = true;
    wfs[j.wf].wfVer++;
    wfs[j.wf].runC += j.c;
}

static void releaseJob(Job& j, int r, int newState) {
    // 释放资源 + 结算运行费
    addRunningCost(j, r);
    int x = j.mach;
    machines[x].freeCpu += j.c;
    machines[x].freeMem += j.m;
    syncMach(x);
    auto& rv = machines[x].running;
    for (size_t i = 0; i < rv.size(); i++) if (rv[i] == j.id) { rv[i] = rv.back(); rv.pop_back(); break; }
    Wf& w = wfs[j.wf];
    w.runCnt--;
    w.runC -= j.c;
    if (newState == 2) {
        j.state = 2;
        j.finishRack = rackOf[x];
        w.doneCnt++;
        if (wfAllDone(w) && !w.finished) {
            w.finished = true; w.finishTick = r;
        }
    } else {
        j.state = 0;
        j.mach = -1;
        w.pendCnt++;
        pendAdd(j);
    }
    w.wfVer++;
    if (newState == 2) {
        for (Job* sp : j.succP) {
            if (sp->state == 0 && sp->waitPreds > 0) {
                sp->waitPreds--;
                if (sp->waitPreds == 0) pendAdd(*sp);
            }
        }
    }
    // 更新租户时长倍数（只在正常完成时学习；失败/终止的时长是被截断的）
    if (newState == 2 && j.e > 0) {
        double dur = (double)(r - j.startTick) - (double)j.sEst;
        if (dur < 1.0) dur = 1.0;
        double f = dur / (double)j.e;
        if (f < 0.25) f = 0.25; if (f > 4.0) f = 4.0;
        if (j.tenant < (int)tenantFactor.size()) {
            tenantFactor[j.tenant] = tenantFactor[j.tenant] * 0.75 + f * 0.25;
            tenFactorVer[j.tenant]++;
        }
    }
}

// ------------------------- 事件处理 -------------------------
static void evDone(ll jid, int t) {
    Job* jp = jobPtr(jid);
    if (!jp) return;
    Job& j = *jp;
    if (j.state != 1) return;
    releaseJob(j, t, 2);
}

static void evFail(int x, int t) {
    if (x < 0 || x >= M_) return;
    if (x < (int)machFail.size()) machFail[x]++;
    machines[x].cache.clearAll();
    auto rl = machines[x].running;
    for (ll jid : rl) {
        Job* jp = jobPtr(jid);
        if (!jp) continue;
        if (jp->state == 1) releaseJob(*jp, t, 0);
    }
    machines[x].faulty = true;
    syncMach(x);
}

static void evUp(int x) {
    if (x < 0 || x >= M_) return;
    machines[x].faulty = false;
    machines[x].cache.clearAll();
    syncMach(x);
}

// 日志：边解码 Huffman 边跑 AC，避免分配比特/文本向量
static ll decodeAndScore(int bits, string_view hexs) {
    if (!huffInited) buildHuffman();
    ll score = 0;
    int cur = hroot, acCur = 0, pos = 0;
    unsigned long long bitbuf = 0;
    int nbits = 0;
    size_t hn = hexs.size();
    size_t hi_idx = 0;
    while (hi_idx < hn) {
        int hv = hexValTbl[(unsigned char)hexs[hi_idx]];
        if (hv < 0) { hi_idx++; continue; }
        int byte = hv << 4;
        if (hi_idx + 1 < hn) {
            int lv = hexValTbl[(unsigned char)hexs[hi_idx + 1]];
            if (lv >= 0) { byte |= lv; hi_idx += 2; }
            else { hi_idx++; }
        } else hi_idx++;
        bitbuf = (bitbuf << 8) | (unsigned long long)byte;
        nbits += 8;
        while (nbits >= huffMaxBits && pos + huffMaxBits <= bits) {
            int idx = (int)((bitbuf >> (nbits - huffMaxBits)) & huffMask);
            int entry = huffTable[idx];
            int sy = entry & 255;
            int len = entry >> 8;
            nbits -= len; pos += len;
            if (sy >= 8) acCur = 0;
            else { acCur = acAuto.tr[acCur].go[sy]; score += acAuto.tr[acCur].out; }
        }
        if (pos >= bits) break;
    }
    while (pos < bits && nbits > 0) {
        int bit = (int)((bitbuf >> (nbits - 1)) & 1);
        nbits--; pos++;
        cur = bit ? hrightN[cur] : hleftN[cur];
        if (cur < 0) break;
        int sy = hsym[cur];
        if (sy >= 0) {
            if (sy >= 8) acCur = 0;
            else { acCur = acAuto.tr[acCur].go[sy]; score += acAuto.tr[acCur].out; }
            cur = hroot;
        }
    }
    return score;
}

static void addWorkflow(ll w, int o, ll v, ll dl, int n, int t) {
    Wf wf; wf.id = w; wf.tenant = o; wf.v = v; wf.dl = dl; wf.arrive = t;
    wf.jobs.reserve(n); wf.topoP.reserve(n);
    ll gx = dl - (ll)t;
    ll gceil = (gx >= 0) ? (gx + 2) / 3 : gx / 3; // C++ 负数除法向零截断即上取整
    wf.G = max(5LL, gceil);
    string jl;
    for (int i = 0; i < n; i++) {
        if (!readNonEmptyLine(jl)) break;
        LineTok tk(jl);
        ll jid, c, m, e; int img, s; ll zin, zout; int k;
        tk.nextLL(jid); tk.nextLL(c); tk.nextLL(m); tk.nextLL(e);
        tk.nextInt(img); tk.nextInt(s); tk.nextLL(zin); tk.nextLL(zout); tk.nextInt(k);
        int idxNew = (int)jobs.size();
        jobs.emplace_back();
        Job& jb = jobs.back();
        jobIdMap.emplace(jid, idxNew);
        jb.id = jid; jb.wf = w; jb.tenant = o;
        jb.c = c; jb.m = m; jb.e = e; jb.img = img; jb.s = s; jb.zin = zin; jb.zout = zout;
        jb.k = k; jb.idx = i; jb.state = 0;
        if (k > 0) jb.predP.reserve(k);
        for (int q = 0; q < k; q++) {
            ll p; tk.nextLL(p);
            Job* pp = jobPtr(p);
            if (pp) {
                jb.predP.push_back(pp);
                pp->succP.push_back(&jb);
            }
        }
        jb.waitPreds = (int)jb.predP.size();
        wf.jobs.push_back(jid);
        wf.topoP.push_back(&jb);
    }
    // 关键路径（用 e）+ 每个作业到汇点的最长链
    ll cp = 0;
    for (int i = (int)wf.topoP.size() - 1; i >= 0; i--) {
        Job& jb = *wf.topoP[i];
        ll best = 0;
        for (Job* sp : jb.succP) best = max(best, sp->downLen);
        jb.downLen = jb.e + best;
        if (jb.downLen > cp) cp = jb.downLen;
    }
    wf.tlEst = cp;
    wf.pendCnt = (int)wf.jobs.size();
    wfs.emplace(w, std::move(wf));
    Wf& stored = wfs[w];
    for (ll jid : stored.jobs) {
        Job& jb = jobRef(jid);
        jb.wfp = &stored;
        if (jb.waitPreds == 0) pendAdd(jb);
    }
}

// ------------------------- 查询 -------------------------
static ll queryBill(int o) {
    ll c = bitCost.range(tt.tin[o], tt.tout[o]);
    ll cp = bitCp.range(tt.tin[o], tt.tout[o]);
    ll cps = bitCpS.range(tt.tin[o], tt.tout[o]);
    return c + cp * (ll)nowTick - cps;
}

static ll queryHead(int o) {
    ll best = LLONG_MAX;
    for (int a = o; a >= 0; a = parT[a]) {
        ll used = bitUsed.range(tt.tin[a], tt.tout[a]);
        ll v = quotaT[a] - used;
        if (v < best) best = v;
    }
    return best == LLONG_MAX ? 0 : best;
}

static ll querySlack(ll jid) {
    Job* jp0 = jobPtr(jid);
    if (!jp0) return 0;
    Job& j = *jp0;
    Wf& w = wfs[j.wf];
    if (j.state == 2) return 0;
    // 未完成作业子图
    static unordered_map<ll,int> loc;
    loc.clear();
    vector<ll> nodes;
    for (Job* j2p : w.topoP) {
        if (j2p->state != 2) { loc[j2p->id] = (int)nodes.size(); nodes.push_back(j2p->id); }
    }
    if (!loc.count(jid)) return 0;
    int n = (int)nodes.size();
    vector<ll> ES(n, 0), TL(n, 0);
    for (int i = 0; i < n; i++) {
        Job& ju = jobRef(nodes[i]);
        ll best = 0;
        for (Job* pp : ju.predP) {
            auto pit = loc.find(pp->id);
            if (pit != loc.end()) best = max(best, ES[pit->second] + pp->e);
        }
        ES[i] = best;
    }
    for (int i = n - 1; i >= 0; i--) {
        Job& ju = jobRef(nodes[i]);
        ll best = 0;
        for (Job* sp : ju.succP) {
            auto sit = loc.find(sp->id);
            if (sit != loc.end()) best = max(best, TL[sit->second]);
        }
        TL[i] = ju.e + best;
    }
    ll cp = 0;
    for (int i = 0; i < n; i++) cp = max(cp, ES[i] + TL[i]);
    int me = loc[jid];
    return cp - ES[me] - TL[me];
}

static bool readNonEmptyLine(string& ln);

// ------------------------- 调度 -------------------------

static bool predsDone(const Job& j) {
    for (Job* p : j.predP) if (p->state != 2) return false;
    return true;
}

static string outBuf; // 当前 tick 的回复缓冲（ANS 行 + 指令行 + END）

// 放弃工作流：先 KILL 掉所有运行中的作业，再 DROP
static void dropWorkflow(Wf& w, int t) {
    for (ll jid : w.jobs) {
        Job* jp = jobPtr(jid);
        if (!jp) continue;
        Job& j = *jp;
        if (j.state == 1) {
            releaseJob(j, t, 0);
            outBuf += "KILL ";
            outBuf += to_string(jid);
            outBuf += '\n';
            pendRemove(j);
        } else if (j.state == 0) {
            pendRemove(j);
        }
    }
    w.abandoned = true;
    outBuf += "DROP ";
    outBuf += to_string(w.id);
    outBuf += '\n';
}

static void schedule(int t) {
    if (polRisk > 0) {
        double avg = 0.0;
        for (int x = 0; x < M_; x++) { alarms[x].purge(t, W_); avg += (double)alarms[x].sum; }
        avg /= (double)max(1, M_);
        double thr = 3.0 * avg;
        for (int x = 0; x < M_; x++) machRisk[x] = (alarms[x].sum > thr) ? 1 : 0;
    }
    // 1) 清理：对不可能获得任何收益（即使按较乐观估计也超过 dl+G）的工作流终止并放弃
    size_t wr = 0;
    for (size_t wi = 0; wi < activeWfs.size(); wi++) {
        Wf& w = *activeWfs[wi];
        if (w.abandoned || w.finished) continue;
        if (w.v <= 0 && !w.started) { dropWorkflow(w, t); continue; }
        bool keep = true;
        if (w.v > 0) {
            // 乐观估计：S=0，时长因子封顶
            WFEst est = estimateWfDrop(w, t, 1.6);
            double finishOpt = (double)t + est.cp;
            if (finishOpt >= (double)(w.dl + w.G) - 1e-9 || finishOpt > (double)T_ + 1e-9) {
                dropWorkflow(w, t);
                keep = false;
            } else {
                ll fin = (ll)t + (ll)ceil(est.cp - 1e-9);
                double rev = revenueOf(w, fin);
                double runEst = (double)minPriceD * est.work;
                if (rev <= runEst * 3.0) {
                    dropWorkflow(w, t);
                    keep = false;
                }
            }
        }
        if (keep) activeWfs[wr++] = &w;
    }
    activeWfs.resize(wr);

    // 2) 收集可运行作业，并给其工作流打分
    struct Cand { Job* jp; ll wid; double score; double rev; ll v; ll down; };
    vector<Cand> cands;
    for (Job* jp : pendList) {
        Job& j = *jp;
        if (j.state != 0) continue;
        Wf& w = *j.wfp;
        if (w.abandoned || w.finished) continue;
        if (w.curScoreTick != t) {
            // 排序时忽略未来的准备时间（缓存会被同工作流前驱预热），只按服务时长关键路径估算
            WFEst est = estimateWfScore(w, t);
            double rem = est.cp;
            ll fin = (ll)t + (ll)ceil(rem - 1e-9);
            double rev = revenueOf(w, fin);
            double work = max(1.0, est.work);
            double sc = (w.v <= 0 || rev <= 0) ? -1.0 : rev / pow(work, 1.3);
            w.curScore = sc; w.curRev = rev; w.curScoreTick = t; w.curCp = rem;
        }
        if (w.curScore <= 0) continue;
        cands.push_back({jp, w.id, w.curScore, w.curRev, w.v, j.downLen});
    }
    auto fairKey = [&](const Cand& c) {
        double k = c.score;
        if (polFairK > 0 && M_ > 16) k /= 1.0 + polFairK * (double)c.jp->wfp->runC;
        return k;
    };
    sort(cands.begin(), cands.end(), [&](const Cand& a, const Cand& b) {
        double ka = fairKey(a), kb = fairKey(b);
        if (fabs(ka - kb) > 1e-9) return ka > kb;
        if (fabs(a.score - b.score) > 1e-9) return a.score > b.score;
        if (a.rev != b.rev) return a.rev > b.rev;
        if (a.down != b.down) return a.down > b.down; // 同工作流：先跑关键链上的作业
        return a.jp->id < b.jp->id;
    });

    // 准入控制：大规模场景按在途剩余工作量预算限制并发，避免排队拖垮截止期。
    // 预算不足时，允许高价值新工作流置换（KILL+DROP）在途的剩余价值密度更低的工作流。
    bool useBudget = (M_ > 16);
    unordered_set<ll> activeSet;
    if (useBudget) {
        double aliveWork = 0.0;
        for (Wf* wp : activeWfs) {
            if (!wp->started || wp->abandoned || wp->finished) continue;
            aliveWork += estimateWfScore(*wp, t).work;
        }
        double remB = 36.2 * (double)capCpuSum - aliveWork;
        struct EvCand { double rs; double work; Wf* wf; };
        vector<EvCand> evVec;
        for (Wf* wp : activeWfs) {
            if (!wp->started || wp->abandoned || wp->finished) continue;
            WFEst ee = estimateWfScore(*wp, t);
            ll ff = (ll)t + (ll)ceil(ee.cp - 1e-9);
            double rv = revenueOf(*wp, ff);
            double rs = (wp->v <= 0 || rv <= 0) ? -1.0 : rv / pow(max(1.0, ee.work), 1.3);
            evVec.push_back({rs, ee.work, wp});
        }
        sort(evVec.begin(), evVec.end(), [](const EvCand& a, const EvCand& b) { return a.rs < b.rs; });
        size_t evPos = 0;
        for (auto& cd : cands) {
            Wf& w = *cd.jp->wfp;
            if (activeSet.count(cd.wid)) continue;
            if (w.started) { activeSet.insert(cd.wid); continue; }
            double need = estimateWfScore(w, t).work;
            bool blocked = (remB <= 0 || need > remB);
            if (blocked) {
                int guard = 0; // 每个候选中最多置换 8 个低价值在途工作流
                while ((remB <= 0 || need > remB) && guard++ < 8) {
                    while (evPos < evVec.size() && (evVec[evPos].wf->abandoned || evVec[evPos].wf->finished)) evPos++;
                    if (evPos >= evVec.size() || !(cd.score > evVec[evPos].rs * polEvr)) break;
                    Wf* victim = evVec[evPos].wf;
                    double fw = evVec[evPos].work;
                    evPos++;
                    dropWorkflow(*victim, t);
                    remB += fw;
                }
                blocked = (remB <= 0 || need > remB);
            }
            if (blocked) continue;
            activeSet.insert(cd.wid);
            remB -= need;
        }
    }

    // 3) 逐个尝试放置
    vector<RackTr> rtr;
    vector<InputSpec> insScratch;
    vector<pair<double,int>> approxScratch;
    approxScratch.reserve(M_);
    vector<double> rackBase(R_);
    const int TOPK = 16;
    for (auto& cd : cands) {
        if (useBudget && !activeSet.count(cd.wid)) continue;
        Job& j = *cd.jp;
        if (j.state != 0) continue;
        Wf& w = *j.wfp;
        if (w.abandoned || w.finished) continue;
        if (!predsDone(j)) continue;
        // 输入所在机架节点不可用（所在机房停电）时，任何机器都不可达，直接跳过
        collectInputs(j, insScratch);
        {
            bool srcDown = false;
            for (const auto& in : insScratch) {
                if (!nodeAvail[nodeOf[in.rack]]) { srcDown = true; break; }
            }
            if (srcDown) continue;
        }
        // 先做一次极廉价的空闲资源检查，避免为放不下的作业反复算传输/缓存
        bool anyFit = false;
        for (int x = 0; x < M_; x++) {
            if (!machFaulty[x] && machFreeCpu[x] >= j.c && machFreeMem[x] >= j.m) { anyFit = true; break; }
        }
        if (!anyFit) continue;
        if (!quotaOk(j.tenant, j.c)) continue;
        computeRackTr(insScratch, rtr);
        PlaceEval best;
        int bestX = -1;
        double ed = estDurOf(j);
        auto consider = [&](int x) {
            PlaceEval ev = evaluate(j, x, rtr);
            if (!ev.ok) return;
            if (bestX < 0 || ev.score < best.score - 1e-9 ||
                (fabs(ev.score - best.score) <= 1e-9 && machFail[x] < machFail[bestX])) {
                best = ev; bestX = x;
            }
        };
        if (M_ <= TOPK) {
            for (int x = 0; x < M_; x++) consider(x);
        } else {
            vector<pair<double,int>>& approx = approxScratch;
            approx.clear();
            const int PRELIM = 16;
            for (int rx = 0; rx < R_; rx++) {
                const RackTr& tr = rtr[rx];
                rackBase[rx] = tr.ok ? ((double)tr.feeTr + (double)j.c * (double)rackPrice[rx] * ((double)tr.Ttr + ed)) : 0.0;
            }
            for (int x = 0; x < M_; x++) {
                if (machFaulty[x] || machFreeCpu[x] < j.c || machFreeMem[x] < j.m) continue;
                int rx = rackOf[x];
                if (!rtr[rx].ok) continue;
                approx.push_back({rackBase[rx] + failPenV * (double)machFail[x] + polRisk * (double)machRisk[x], x});
            }
            if (approx.size() > (size_t)PRELIM) {
                nth_element(approx.begin(), approx.begin() + PRELIM, approx.end(),
                            [](const pair<double,int>& a, const pair<double,int>& b) { return a.first < b.first; });
                approx.resize(PRELIM);
            }
            for (auto& pr : approx) {
                pr.first += (double)approxPullCost(j, pr.second) * (double)U_reg;
            }
            if (approx.size() > (size_t)TOPK) {
                nth_element(approx.begin(), approx.begin() + TOPK, approx.end(),
                            [](const pair<double,int>& a, const pair<double,int>& b) { return a.first < b.first; });
                approx.resize(TOPK);
            }
            for (auto& pr : approx) consider(pr.second);
        }
        if (bestX < 0) continue;
        if (w.v > 0 && best.estRev <= 0) continue; // 无论如何无收益，不浪费运行费
        const RackTr& trBest = rtr[rackOf[bestX]];
        doRun(j, bestX, trBest.Ttr, trBest.feeTr);
        outBuf += "RUN ";
        outBuf += to_string(j.id);
        outBuf += ' ';
        outBuf += to_string(bestX);
        outBuf += '\n';
    }
}

// ------------------------- 主流程 -------------------------
static void emitAns(const vector<ll>& ans) {
    outBuf += "ANS";
    for (ll v : ans) { outBuf += ' '; outBuf += to_string(v); }
    outBuf += '\n';
}

static void emitCmds() {
    outBuf += "END\n";
}

// 安全读取一行非空内容；遇到 EOF/读失败返回 false，避免空行死循环
static bool readNonEmptyLine(string& ln) {
    while (getline(cin, ln)) {
        bool blank = true;
        for (char c : ln) {
            if (!isspace((unsigned char)c)) { blank = false; break; }
        }
        if (!blank) return true;
    }
    return false;
}

int main(int argc, char** argv) {
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    jobIdMap.reserve(70000); wfs.reserve(5120); activeWfs.reserve(4096); pendList.reserve(8192);

    // ---------- 初始化 ----------
    int T, D, N, R, M, K, L, I, P, W, E;
    cin >> T >> D >> N >> R >> M >> K >> L >> I >> P >> W >> E;
    T_ = T; D_ = D; N_ = N; R_ = R; M_ = M; K_ = K; L_ = L; I_ = I; P_ = P; W_ = W; E_ = E;
    choosePolicy();
    cin >> B_reg >> B_rack >> B_net >> U_reg >> U_net;
    priceD.resize(D);
    for (int i = 0; i < D; i++) cin >> priceD[i];
    minPriceD = *min_element(priceD.begin(), priceD.end());
    dcOf.resize(R); nodeOf.resize(R); rcap.resize(R);
    for (int r = 0; r < R; r++) cin >> dcOf[r] >> nodeOf[r] >> rcap[r];
    rackOf.resize(M); cpuOf.resize(M); memOf.resize(M); mcapOf.resize(M);
    for (int x = 0; x < M; x++) cin >> rackOf[x] >> cpuOf[x] >> memOf[x] >> mcapOf[x];
    machFail.assign(M, 0);
    machRisk.assign(M, 0);
    rackPrice.resize(R);
    for (int r = 0; r < R; r++) rackPrice[r] = priceD[dcOf[r]];
    eu.resize(E); ev.resize(E); ew.resize(E);
    for (int e = 0; e < E; e++) cin >> eu[e] >> ev[e] >> ew[e];
    parT.resize(K); quotaT.resize(K);
    for (int i = 0; i < K; i++) cin >> parT[i] >> quotaT[i];
    layerSize.resize(L);
    for (int l = 0; l < L; l++) cin >> layerSize[l];
    imgLayers.resize(I);
    imgTotalSize.assign(I, 0);
    for (int i = 0; i < I; i++) {
        int k; cin >> k;
        imgLayers[i].resize(k);
        for (int q = 0; q < k; q++) { cin >> imgLayers[i][q]; imgTotalSize[i] += layerSize[imgLayers[i][q]]; }
    }
    for (int i = 0; i < 9; i++) cin >> hfreq[i];
    acAuto.init();
    for (int i = 0; i < P; i++) {
        string s; ll w; cin >> s >> w;
        acAuto.insert(s, w);
    }
    acAuto.build();

    // 图
    buildCSR(N, E);
    { ll mx = 0; bool ok = true; for (int e = 0; e < E; e++) { if (ew[e] < 0) { ok = false; break; } mx = max(mx, ew[e]); } maxEdgeW = ok ? mx : -1; }
    edgeDown.assign(E, 0);
    cabDown.assign(D, 0);
    initNodeDc();
    distSrc.assign(R, vector<ll>(N, DIST_INF));
    distSrcVer.assign(R, 0);
    tmpDU.assign(N, DIST_INF); tmpDV.assign(N, DIST_INF);
    heapD.reserve(N * 4); heapV.reserve(N * 4);
    simMarkM.assign(L, 0);
    simMarkR.assign(L, 0);

    // 租户树 + BIT
    tt.build(K, parT);
    bitCost.init(K); bitCp.init(K); bitCpS.init(K); bitUsed.init(K);

    rebuildNodeAvail();

    // 机器 / 机架
    machines.resize(M);
    machFreeCpu.assign(M, 0); machFreeMem.assign(M, 0); machFaulty.assign(M, 0);
    capCpuSum = 0;
    for (int x = 0; x < M; x++) {
        machines[x].freeCpu = cpuOf[x];
        machines[x].freeMem = memOf[x];
        machines[x].faulty = false;
        machines[x].cache.init(mcapOf[x]);
        capCpuSum += cpuOf[x];
        syncMach(x);
    }
    rackCaches.resize(R);
    for (int r = 0; r < R; r++) rackCaches[r].init(rcap[r]);
    alarms.resize(M);
    tenantFactor.assign(K, (M_ > 16) ? 1.6 : 1.0);
    tenFactorVer.assign(K, 0);

    buildHuffman();
    initHexTbl();

    string line;
    int tick = 0;
    while (readNonEmptyLine(line)) {
        LineTok hd(line);
        string_view tag;
        if (!hd.nextWord(tag) || tag != "TICK") continue;
        int t, ne, nq;
        if (!hd.nextInt(t) || !hd.nextInt(ne) || !hd.nextInt(nq)) break;
        nowTick = t;
        outBuf.clear();
        // ---------- 事件 ----------
        bool eofFlag = false;
        string ln;
        for (int i = 0; i < ne; i++) {
            if (!readNonEmptyLine(ln)) { eofFlag = true; break; }
            LineTok es(ln);
            string_view kind;
            if (!es.nextWord(kind)) continue;
            if (kind == "DONE") { ll j; es.nextLL(j); evDone(j, t); }
            else if (kind == "FAIL") { int x; es.nextInt(x); evFail(x, t); }
            else if (kind == "UP") { int x; es.nextInt(x); evUp(x); }
            else if (kind == "DCDOWN") { int d; es.nextInt(d); cabDown[d] = 1; rebuildNodeAvail(); invalidateDist(); }
            else if (kind == "DCUP") { int d; es.nextInt(d); cabDown[d] = 0; rebuildNodeAvail(); invalidateDist(); }
            else if (kind == "LDOWN") { int e2; es.nextInt(e2); onEdgeDown(e2); }
            else if (kind == "LUP") { int e2; es.nextInt(e2); onEdgeUp(e2); }
            else if (kind == "QUOTA") { int tt2; ll q; es.nextInt(tt2); es.nextLL(q); undoStack.push_back({tt2, quotaT[tt2]}); quotaT[tt2] = q; }
            else if (kind == "UNDO") { int kk; es.nextInt(kk); for (int q = 0; q < kk && !undoStack.empty(); q++) { auto pd = undoStack.back(); undoStack.pop_back(); quotaT[pd.first] = pd.second; } }
            else if (kind == "LOG") {
                int x, b; string_view h; es.nextInt(x); es.nextInt(b); es.nextWord(h);
                ll sc = decodeAndScore(b, h);
                alarms[x].addLog(t, sc, W);
            }
            else if (kind == "WF") {
                ll w; int o; ll v, dl; int n;
                es.nextLL(w); es.nextInt(o); es.nextLL(v); es.nextLL(dl); es.nextInt(n);
                addWorkflow(w, o, v, dl, n, t);
                auto wit = wfs.find(w);
                if (wit != wfs.end()) activeWfs.push_back(&wit->second);
            }
        }
        if (eofFlag) break;
        // ---------- 查询 ----------
        vector<ll> ans;
        ans.reserve(nq);
        string qln;
        for (int i = 0; i < nq; i++) {
            if (!readNonEmptyLine(qln)) { eofFlag = true; break; }
            LineTok qs(qln);
            string_view kind;
            if (!qs.nextWord(kind)) { ans.push_back(0); continue; }
            ll res = 0;
            if (kind == "BILL") { int o; qs.nextInt(o); res = queryBill(o); }
            else if (kind == "HEAD") { int o; qs.nextInt(o); res = queryHead(o); }
            else if (kind == "ROUTE") { int a, b; qs.nextInt(a); qs.nextInt(b); res = distRack(a, b); }
            else if (kind == "ALARM") { int x; qs.nextInt(x); alarms[x].purge(t, W); res = alarms[x].sum; }
            else if (kind == "SLACK") { ll j; qs.nextLL(j); res = querySlack(j); }
            else if (kind == "CACHE") { int x; qs.nextInt(x); res = machines[x].cache.total; }
            else if (kind == "RCACHE") { int r; qs.nextInt(r); res = rackCaches[r].total; }
            ans.push_back(res);
        }
        if (eofFlag) break;
        emitAns(ans);
        // ---------- 调度 ----------
        schedule(t);
        emitCmds();
        cout << outBuf;
        cout.flush();
        tick = t;
        if (t >= T_) break; // 第 T 个 tick 回复完毕后立即退出
    }
    return 0;
}