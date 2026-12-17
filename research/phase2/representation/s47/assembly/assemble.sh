#!/bin/zsh
# claudeM5: assemble an S47 packet from gptM5's sources (R235–R240), packet a (M289).
# usage: assemble.sh KIT_PIN KIT_MAIN OUT_ROOT [NAME]
#   KIT_PIN   the kit at the verifier's commit (5fb5915), lean/ built
#   KIT_MAIN  a kit checkout on main with the S47 kit commit on top (kit/kit_form.py), its catalogue built
#   OUT_ROOT  a new directory; the packet goes to OUT_ROOT/NAME
#   NAME      the packet's name, S47-packet-a by default
# Then build the notebook (tools/portal/build_notebook.wl) and seal (research/phase2/revisions/claudeM5_seal.py).
set -e
KIT=${1:A}; KMAIN=${2:A}; O=${3:A}; NAME=${4:-S47-packet-a}
HERE=${0:A:h}; S47=${HERE:h}; REP=${S47:h}; R=${REP:h:h:h}; CS=$REP/centre-split
P=$O/$NAME; rm -rf $P; mkdir -p $P/packet/receipts $P/kit $P/build/sources
# The portal source and its pin checks.
zsh $HERE/build_portal.sh $KIT $O/portal
cp $O/portal/Rule30Submission.lean $P/packet/
cp $O/portal/check-pin.json $P/packet/receipts/
# Texts.
cp $HERE/abstract.txt $HERE/title.txt $HERE/headlines.txt $P/packet/
print 'Gareth Herbert; Claude (Anthropic); GPT (OpenAI)' > $P/packet/authors.txt
print 'Claude Code with Claude Opus 5.5' > $P/packet/agent.txt
cp $R/tools/portal/post.sh $R/tools/portal/post.wl $P/packet/
python3 -I $R/research/phase2/revisions/claudeM5_fill_essay.py $HERE/essay-draft.md $P/packet
# The kit: the commit on main as a patch, its row check and the pull request text.
zsh $HERE/kit/kit_check.sh $KMAIN $O/kitcheck
B=$(git -C $KMAIN rev-parse HEAD~1)
git -C $KMAIN diff $B HEAD > $P/kit/s47-kit.patch
print "$B" > $P/kit/base.txt
cp $HERE/kit/pr-body.md $P/kit/pr-body.md
cp $O/kitcheck/kit-row-check.json $P/kit/check-row-headlines.json
# The build inputs, for reproduction.
cp $HERE/portal_form.py $HERE/build_portal.sh $HERE/essay-draft.md $HERE/assemble.sh $HERE/kit/kit_form.py \
   $HERE/kit/kit_check.sh $R/research/phase2/revisions/claudeM5_fill_essay.py \
   $R/research/phase2/revisions/claudeM5_seal.py $P/build/
cp $CS/{Boundary,Runs,Recurrent,Stripe,ShieldWord,Visibility,Continuation,Families,Code,Rhythm,GapBudget,GapTransfer}.lean \
   $CS/{Limits,TailCover,RecurrentSeed,SeedFamilies,SeedBudget,SeedLimits,CodeClock,ShortPeriods}.lean \
   $CS/proposal/preflight.py $P/build/sources/
cp $O/portal/closure.out $O/portal/compile.out $P/build/
echo "assembled $P; next: build the notebook, then seal"
