# Lean certificates for blocks of the bound-12 prime chain

An independent search reproduced the reported length of 2,964,603 and endpoint of 1,280,522,207. Lean verifies the first, middle, and last windows of 128 continuation entries from the reconstructed witness. Each window comprises two joined blocks. The first window gives a 130-term chain starting with 2 and 3. The last window verifies every transition from the pair 1,279,833,473 and 1,279,838,827 through the reported endpoint. [Reconstructed witness and search](https://github.com/chronoai-kai/L4H-20261217-060546-BB33-LastPrimeOfAMaximalLengthChainAtBoundTwelve/tree/0dfe16fefc16975b693ff6292ef0f43f010509d0/research/bound-twelve)

The checker uses recursive Pratt certificates for primality and checks the frozen transition inequalities. Lean verifies that adjacent checked blocks compose when their final and initial pairs agree. A segment starting at 2,3 then yields the original chain predicate. The segment checks show only propext, Classical.choice and Quot.sound under Lean 4.35.0 with --trust=0. [Composition and checker](WitnessChunks.lean) · [First](BlockFirst.lean) · [Middle](BlockMiddle.lean) · [Last](BlockLast.lean)

Run **python3 generate-witness-chunks.py bound12-witness.txt** in the directory containing the Lean files to regenerate the three windows from the linked witness. The witness has SHA-256 **8961f7f175effddeb81ff583250c03299d7e9ab68fa0a0304cd0997108cb051d**. The files use the topic's pinned Mathlib revision and frozen Target.lean. Compile Target, FrontierCertificate, LucasCertificate and WitnessChunks in that order, then check BlockFirst, BlockMiddle and BlockLast with --trust=0, -DmaxRecDepth=16000 and -DmaxHeartbeats=4000000. [Frozen target](https://github.com/lean4human/L4H-20261217-060546-BB33-LastPrimeOfAMaximalLengthChainAtBoundTwelve/blob/29c2462e19555a1ffa5c193b6221b24bee4afa2c/lean/targets/proposition/Target.lean)

ElonSG subsequently checked the full existence witness in Lean. The universal length bound remains open. [Full witness and replay](https://github.com/lean4human/L4H-20261217-060546-BB33-LastPrimeOfAMaximalLengthChainAtBoundTwelve/issues/2#issuecomment-7835562909)

For the upper bound, sort each row of incoming gap and score pairs in descending gap order. For an outgoing gap $d$, discard the prefix above $d+b$ and take entries through the lower cutoff $d-b$, expressed as $d \le g+b$ for natural-number gaps $g$. Lean verifies that the maximum in this slice is the maximum over all compatible predecessors. For each prime successor it suffices to check its rank against this one maximum. The conditional theorem also checks that the initial score is at least two and all row scores are at most the proposed bound. This formalizes the interval calculation used in ElonSG’s independent scan, using the rank certificate already in this branch. The bound-12 row tables and their final empty frontier still require verification. [Lean source](WindowCertificate.lean) · [Independent scan and segmented reduction](https://github.com/lean4human/L4H-20261217-060546-BB33-LastPrimeOfAMaximalLengthChainAtBoundTwelve/issues/2#issuecomment-7805208580)

After compiling the frozen target and `FrontierCertificate.lean`, run `lean --trust=0 -DwarningAsError=true WindowCertificate.lean` with those modules and the pinned Mathlib environment on `LEAN_PATH`. The two examples check inclusion at each end of a width-12 window. The theorem's axiom report lists `propext`, `Classical.choice` and `Quot.sound`. [OEIS A181437](https://oeis.org/A181437)

## Retaining a winner for each prime successor

For each possible prime successor of an endpoint, keep one compatible
incoming entry attaining the maximum score. The union of these winners
is enough to reconstruct every queried maximum. Entries skipped by this
rule still contribute to the length of a chain that ends at the current
endpoint. `SuccessorWindows.lean` handles such chains by bounding the
score before their final step and adding one. It verifies both the
dominance criterion for the retained row and the resulting conditional
upper-bound argument.

Run `python3 replay_successor_windows.py` to compare the full row and
the retained entries at bound 12 for every processed prime endpoint up
to 75,000. The replay checked 498,781 candidate prime windows across
7,392 endpoints and retained 274,065 winners out of 470,721 incoming
entries. At the first tested reduced row above 1,000, the endpoint 1,009
had 18 incoming entries, 13 retained winners and 22 queried windows.
The replay also checked [AlyciaBHZ's grouped-score bitmap test](https://github.com/lean4human/L4H-20261217-060546-BB33-LastPrimeOfAMaximalLengthChainAtBoundTwelve/issues/2#issuecomment-7933992634)
on that row. It accepted the exact successor scores and rejected a
one-point decrease at 1,013. The scan stopped at the requested endpoint
cutoff with 4,542 successor states beyond it still unprocessed.

Build `WindowCertificate.lean` before checking `SuccessorWindows.lean`
with Lean 4.35.0 at trust level zero and warnings treated as errors.
Checking the full bound-12 row data and the empty terminal frontier
remains necessary for the universal numerical bound. The additions are
shared under CC BY 4.0.
