# CRED

This repository provides the CRED implementation, instructions for building the code and running the experiments, and detailed experimental results for the following paper.

**When Nearby Regions Suffice: Efficient k-Nearest Neighbor Search over Dynamic Object Sets on Road Networks**

**Authors:** Junshan Feng¹, Yu-Xuan Qiu¹, Weipeng Zhang², Rui Mao²

¹ Beijing Institute of Technology  
² Shenzhen University

[Supplementary Material for CRED (PDF)](CRED-Supplementary-Material.pdf)

CRED supports exact k-nearest neighbor queries over a fixed road network with insertions and deletions in the candidate set.

The implementation retains the internal name `ticket`. All source files, the native build script and the parameter dispatcher are preserved from the experiment version. `SOURCES.sha256` lists their checksums.

| Path | Contents |
| --- | --- |
| `current/src/` | Algorithm implementation and required dependencies |
| `current/code/` | Query and update driver, timing and memory measurement |
| `current/build.sh` | Native build for both density configurations |
| `current/ticket.py` | Parameter selection and execution |
| `current/test_policy.py` | Parameter-selection tests |
| `code/` | Original input generators and answer-verification programs |

Run the commands below from the repository root. Use Linux x86-64, an x86-64-v3 capable CPU, Python 3.10 or later, Bash and a C++20 compiler. The experiment compiler was GCC 13.3.0.

```bash
sha256sum --quiet -c SOURCES.sha256
python3 -B current/test_policy.py
bash current/build.sh
```

The build produces a query/update program and a separate memory-measurement program for each configuration. It uses `-std=c++20 -O3 -DNDEBUG -pthread -march=x86-64-v3`. Run the build in a fresh checkout because its output directory must not already exist.

| Initial candidate density | den | W | L |
| --- | --- | --- | --- |
| 10%, 1%, 0.1% | 10, 100, 1000 | 512 | 384 |
| 0.01% | 10000 | 4096 | 256 |

The selected configuration remains fixed during updates.

Download the physical-distance road graphs from the [DIMACS challenge](https://www.diag.uniroma1.it/~challenge9/download.shtml). Put the decompressed files in `graphs/` using names such as `USA-road-d.NY.gr`. The experiment network codes are NY, BAY, COL, FLA, NW, NE, CAL, LKS, E, W, CTR and USA.

| Experiment | Datasets | Settings |
| --- | --- | --- |
| Exp-1. Varying candidate density | All 12 | *k* = 20, θ ∈ {10%, 1%, 0.1%, 0.01%} |
| Exp-2. Varying *k* | All 12 | θ = 0.1%, *k* ∈ {10, 20, 30, 40} |
| Exp-3. Candidate updates | All 12 for `ins` and `mix`, CTR and USA for `del` | *k* = 20, θ = 0.1%. `ins` and `del` each use 10,000 operations. `mix` interleaves 5,000 insertions and 5,000 deletions. |
| Exp-4. Index construction time and size | All 12 | Default settings (*k* = 20, θ = 0.1%, (*W*, *L*) = (512, 384)) |
| Exp-5. Local search | All 12 | *k* = 20. Each density in Exp-1 is tested with both (*W*, *L*) = (512, 384) and (4096, 256). |
| Exp-6. Benefits of short tables | NY, CAL, LKS, CTR, USA | CRED vs. FarMap at *k* = 20 and θ = 0.1% |
| Exp-7. Large *k* values | CTR, USA | θ = 0.1%, *k* ∈ {20, 200, 2000, 20000}. `big` uses 1,000 insertion–deletion pairs per setting. |

The following commands compile the original preprocessing and verification tools, then prepare NY.

```bash
mkdir -p bin graphs data meta
flags=(-std=c++20 -O3 -DNDEBUG -pthread -march=x86-64-v3)
g++ "${flags[@]}" code/norm.cpp -o bin/norm
g++ "${flags[@]}" code/inputs.cpp -o bin/generate
g++ "${flags[@]}" code/ref14.cpp -o bin/ref14
g++ "${flags[@]}" code/verify14.cpp -o bin/verify14
g++ "${flags[@]}" code/bigref.cpp -o bin/bigref
g++ "${flags[@]}" code/verifybig.cpp -o bin/verifybig

bin/norm NY > meta/NY.normal
python3 -B code/gen.py NY
```

The original generator writes six seed sets. The reported experiments use seed index 0, corresponding to 208351351. For each graph and seed, `q.bin` contains 1,000 warm-up queries followed by 10,000 measured queries. Candidate sets and update sequences are stored under `data/<graph>/<seed_index>/<den>/`. The initial candidate count is the graph's vertex count divided by den, rounded down.

The command format is `seed_index:den:k:task`. Preview the chosen parameters with `--plan`.

```bash
python3 -B current/ticket.py --plan NY 0:1000:20:q 0:10000:20:q
R14_OUT=runs/query python3 -B current/ticket.py NY 0:1000:20:q
```

The result directory for that measured query is `runs/query/512-384/ticket/NY/0/1000/20/`. Its `q.ns` file contains 10,000 unsigned little-endian 64-bit nanosecond samples. Query time in microseconds is their sum divided by 10,000,000. Initialization and graph loading are measured separately.

| Task | Operation |
| --- | --- |
| `q` | Query workload |
| `init` | Static preprocessing and candidate initialization |
| `space` with `--memory` | Separate memory measurement |
| `warm` | Update warm-up |
| `ins.b`, `ins.p`, `ins.a` | Insertion block timing, individual timing and answer verification |
| `del.b`, `del.p`, `del.a` | Deletion workload on CTR and USA |
| `mix.b`, `mix.p`, `mix.a` | Mixed insertion/deletion workload |
| `pair.b`, `pair.p`, `pair.a` | Paired updates |
| `warmbig`, `big.b`, `big.p`, `big.a` | Large-k paired updates on CTR and USA |

Each task starts from the initial candidate set. Use a distinct output directory for each new measurement because the native driver skips tasks with completed result files.

```bash
R14_OUT=runs/insert python3 -B current/ticket.py NY \
    0:1000:20:warm 0:1000:20:ins.b 0:1000:20:ins.p 0:1000:20:ins.a
R14_OUT=runs/space python3 -B current/ticket.py --memory NY 0:1000:20:space

bin/ref14 1 NY 0 q
bin/verify14 gold/NY/0/1000/q.gold \
    runs/query/512-384/ticket/NY/0/1000/20/q.out 20 q data/NY/0/q.bin
```

The independent verifier accepts equal-distance ties and checks that each answer contains distinct valid candidates. Query and update timing uses one thread. For comparable measurements, bind a job to an idle CPU with `taskset -c <cpu>` and give large graphs sufficient memory.
