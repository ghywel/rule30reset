#!/bin/zsh
# claudeM5: assemble the S51 packet: claudeM5's onset-report module (M313), which extends gptM5's R310 to every
# initial row and proves its window lengths optimal.
# usage: assemble.sh KIT_PIN KIT_MAIN OUT_ROOT [NAME]
#   KIT_PIN   the kit at the verifier's commit (5fb5915), lean/ built
#   KIT_MAIN  a kit checkout on main with the S51 kit commit on top (kit/kit_form.py), its catalogue built
#   OUT_ROOT  a new directory; the packet goes to OUT_ROOT/NAME
#   NAME      the packet's name, S51-packet-a by default
# Then build the notebook (tools/portal/build_notebook.wl) and seal (research/phase2/revisions/claudeM5_seal.py).
set -e
KIT=${1:A}; KMAIN=${2:A}; O=${3:A}; NAME=${4:-S51-packet-a}
HERE=${0:A:h}; S51=${HERE:h}; TEN=${S51:h}; R=${TEN:h:h:h}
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
git -C $KMAIN diff $B HEAD > $P/kit/s51-kit.patch
print "$B" > $P/kit/base.txt
cp $HERE/kit/pr-body.md $P/kit/pr-body.md
cp $O/kitcheck/kit-row-check.json $P/kit/check-row-headlines.json
cp $O/kitcheck/kit-headlines.txt $P/kit/headlines.txt
cp $O/kitcheck/kitscope.txt $P/kit/kitscope.txt
# The build inputs, for reproduction.
cp $HERE/portal_form.py $HERE/build_portal.sh $HERE/essay-draft.md $HERE/assemble.sh $HERE/kit/kit_form.py \
   $HERE/kit/kit_check.sh $HERE/kit/row.md $R/research/phase2/revisions/claudeM5_fill_essay.py \
   $R/research/phase2/revisions/claudeM5_seal.py $P/build/
cp $TEN/reports/OnsetReports.lean $TEN/reports/reports.py $TEN/reports/reports.txt $TEN/jumps/Jump.lean \
   $TEN/jumps/Odd.lean $TEN/jumps/Returns.lean $P/build/sources/
cp $O/portal/closure.out $O/portal/compile.out $P/build/
rm -rf $HERE/__pycache__ $HERE/kit/__pycache__
echo "assembled $P; next: build the notebook, then seal"
