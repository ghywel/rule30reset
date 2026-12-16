#!/bin/zsh
# claudeM5: assemble S45 packet b (R216 repairs) in one of its two import forms, for the owner's choice (M278).
# usage: assemble_b.sh VARIANT KIT_PIN KIT_PR OUT_ROOT
#   VARIANT  root    imports the kit root Rule30PrizeKit, as the portal's instructions ask (R216 finding 3)
#            direct  imports Rule30Prize itself, as packet a did; the proof's closure holds no Mathlib
#   KIT_PIN  the kit at the verifier's commit, `lake build Rule30PrizeKit` done (see build_portal.sh)
#   KIT_PR   the fork checkout with the kit commit on b679dcf, built, from kit_form.py and kit_b.py
#   OUT_ROOT a directory holding kit-row-check.json (Check.lean on the kit module's five headlines); the packet goes
#            to OUT_ROOT/S45-packet-b-VARIANT
# Both forms carry the abstract with R216's opening sentence and the same kit patch and pull request text.
set -e
V=$1; KIT=${2:A}; KPR=${3:A}; O=${4:A}
HERE=${0:A:h}; S45=${HERE:h}; R=${S45:h:h:h:h}
PIN=5fb591588cfa869bfdc47946799b5ddd70a903d1; KITBASE=b679dcf554429bfd3fffeaaf3978920fe8de1439
case $V in root) D=essay-draft-root.md; F=;; direct) D=essay-draft.md; F=direct;; *) echo "variant root or direct"; exit 2;; esac
P=$O/S45-packet-b-$V; rm -rf $P; mkdir -p $P/packet/receipts $P/kit $P/build
# The portal source and its pin checks.
zsh $HERE/build_portal.sh $KIT $O/portal-$V $F
cp $O/portal-$V/Rule30Submission.lean $P/packet/
cp $O/portal-$V/check-pin.json $P/packet/receipts/
# Texts: the abstract with R216's opening sentence; title and headlines as proposed (R208); authors and agent as in a.
cp $HERE/abstract.txt $P/packet/abstract.txt
cp $S45/title.txt $S45/headlines.txt $P/packet/
print 'Gareth Herbert; Claude (Anthropic); GPT (OpenAI)' > $P/packet/authors.txt
print 'Claude Code with Claude Opus 5.5' > $P/packet/agent.txt
cp $R/tools/portal/post.sh $R/tools/portal/post.wl $P/packet/
python3 -I $R/research/phase2/revisions/claudeM5_fill_essay.py $HERE/$D $P/packet
# The kit: the commit on b679dcf as a patch, its row check and the pull request text.
test "$(git -C $KPR rev-parse HEAD~1)" = $KITBASE
git -C $KPR diff $KITBASE HEAD > $P/kit/s45-kit.patch
cp $HERE/kit/pr-body-b.md $P/kit/pr-body.md
cp $O/kit-row-check.json $P/kit/check-Rule30NegabinaryTripling-row-headlines.json
# The build inputs, for reproduction.
cp $HERE/build_portal.sh $HERE/claudeM5_portal_form.py $HERE/claudeM5_core_closure.lean $HERE/$D $HERE/assemble_b.sh \
   $HERE/kit/kit_form.py $HERE/kit/kit_b.py $HERE/kit/kit_row.md $S45/release/split.py \
   $R/research/phase2/revisions/claudeM5_fill_essay.py $R/research/phase2/revisions/claudeM5_seal.py $P/build/
cp $S45/../k146/Rule30Submission.lean $P/build/k146-Rule30Submission.lean
cp $O/portal-$V/closure.out $P/build/closure.out
echo "assembled $P; next: build the notebook, then seal"
