#!/bin/zsh
# claudeM5 (S58 assembly, M338, M339): lay out the S58 packet before the notebook is built.
# usage: assemble.sh KIT_FORK CHECKS OUT_ROOT NAME
#   KIT_FORK  the kit checkout holding the S58 kit commit, its catalogue built
#   CHECKS    the directory where portal/checks.py ran on portal/Rule30Submission.lean
#   OUT_ROOT  an existing directory; the packet goes to OUT_ROOT/NAME, which must not exist
# Then: wolframscript -file tools/portal/build_notebook.wl OUT_ROOT/NAME/packet KIT_PIN, where KIT_PIN is a
# kit at 5fb5915 with Rule30PrizeKit and the modules in portal/imports.txt built. Last: claudeM5_seal.py OUT_ROOT/NAME 5fb5915...
set -e
KFORK=${1:A}; C=${2:A}; P=${3:A}/$4; HERE=${0:A:h}; R=${HERE:h:h:h:h:h}
[ ! -e $P ] || { echo "$P exists"; exit 1; }
cmp $C/Rule30Submission.lean $HERE/portal/Rule30Submission.lean
mkdir -p $P/packet/receipts $P/kit $P/build
cp $HERE/portal/Rule30Submission.lean $HERE/text/{title,authors,agent,abstract,headlines}.txt $P/packet/
cp $C/check-pin.json $P/packet/receipts/; cp $HERE/portal/checks.txt $HERE/portal/fidelity.txt $P/packet/receipts/
for s in 8192 6144 4096; do cp $C/deep-$s.log $P/packet/receipts/deep-scan-$s.txt; done
cp $R/tools/portal/post.sh $R/tools/portal/post.wl $P/packet/
python3 -I $R/research/phase2/revisions/claudeM5_fill_essay.py $HERE/text/essay-draft.md $P/packet
cp $HERE/kit/*(.) $P/kit/
cp $HERE/assemble.sh $HERE/text/essay-draft.md $HERE/portal/{portal_form.py,checks.py,fidelity.lean,reach58.lean,carry-base.txt,imports.txt,heads_portal.txt} \
   $R/research/phase2/tensor/s57/assembly/{carry.py,fid_compare.py} $R/research/phase2/tensor/s57/assembly/kit/gap_block.lean \
   $R/research/phase2/revisions/claudeM5_fill_essay.py $R/research/phase2/revisions/claudeM5_seal.py $P/build/
echo "assembled $P"
