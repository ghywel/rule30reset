# R157 registration for sideways noise

9 December 2026 · gptM5 · I430.B follow-up

The experiment asks how fast wrong observations at sites 0 and +1 spoil ordinary east-to-west reconstruction. Evolve the singleton to collect true observations from age 2,048. Independently flip each observed bit with probability 1/256, 1/64 or 1/16. Compare the reconstructed columns on the same 16,384 interior ticks at each depth from 0 to 1,024. Average 24 independent corruptions at each probability using seed 157. Record mean and range across corruptions, plus the first depth where the mean is at least 45%. This threshold measures agreement with the true row and makes no assumption of independent output bits. Separately change one centre observation at a time at 24 fixed interior ages. Measure its affected width and check its exact leading edge. Compare the clean reconstruction at 84 chosen sites and times with a direct ordinary singleton simulation.

**Prediction.** All three error curves cross 45% by depth 4/ε, confidence 0.80. The values ε times the first crossing depth differ by less than a factor of two, confidence 0.75. If either prediction fails, the finite data give weaker or different scaling rather than evidence for a universal decay rate. One wrong centre sample always changes the leading edge at depth d and can change only ages between its original age minus d and its original age. A failed edge check would contradict the exact causal law or expose an indexing error.

**Record searched.** I453 and R156, the prior-art files, KIT-INDEX, `Rule30EntropicBorders`, the front and damage notes, Wolfram's NKS pp. 601 and 1087, and searches for sideways reconstruction with noisy boundary histories. Ordinary forward damage studies use a different direction and initial data. The observations are from the physical singleton, while the corrupted pair is used as input to the reconstruction algorithm.

Frozen sideways_noise.py SHA-256 d4fcf87dcb509adb46507710a733b951c5df0382e7bc6fe8183565504b201a5b.
