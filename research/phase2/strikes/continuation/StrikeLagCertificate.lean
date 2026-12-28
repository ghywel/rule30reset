module
public import StrikeSourceImages

/-! A finite phase certificate for two missing first-meeting rows. -/

@[expose] public section
namespace Rule30StrikeLagCertificate

open Ruliology.CellularAutomata
open Rule30Diagonals (R)
open Rule30StrikeSourceImages (arrival FirstMeeting arrival_mono_depth)

private def edgeTick (m : Nat) : Nat :=
  (m ^^^ ((m <<< 1) ||| (m <<< 2))) % 2^27

private def state : Nat → Nat
  | 0 => 1
  | t+1 => edgeTick (state t)

private theorem state_bit : ∀ t j, j < 27 → (state t).testBit j = R j t
  | 0, 0, _ => rfl
  | 0, j+1, _ => by
    simp only [state, Rule30Diagonals.R, Rule30Jen.cell]
    have h : 1 / 2 ^ (j+1) = 0 := Nat.div_eq_of_lt (by
      have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ j+1 by omega); omega)
    rw [Nat.testBit_eq_decide_div_mod_eq, h]
    simp; omega
  | t+1, j, hj => by
    rw [state]
    unfold edgeTick
    simp only [Nat.testBit_mod_two_pow, Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftLeft,
      decide_eq_true hj, Bool.true_and]
    cases j with
    | zero => simp [state_bit t 0 (by decide), Rule30Diagonals.R_zero]
    | succ j =>
      cases j with
      | zero =>
        simp [state_bit t 1 (by decide), state_bit t 0 (by decide),
          Rule30Diagonals.R_zero, Rule30Diagonals.R_one_succ]
      | succ k =>
        have e1 : 1 ≤ k+1+1 := by omega
        have e2 : 2 ≤ k+1+1 := by omega
        simp only [decide_eq_true e1, decide_eq_true e2, Bool.true_and,
          show k+1+1-1=k+1 by omega, show k+1+1-2=k by omega]
        rw [state_bit t _ hj, state_bit t _ (by omega), state_bit t _ (by omega)]
        exact (Rule30Diagonals.R_step k t).symm

private def packed : Nat := 0xffffffe49249276db6db9451451d75d75e59659678e38e39041041df7df7e52252275bb5bb9511511d5dd5de56656675435439581581d8fd8fe5048f275f6e9b95232d1d5c1c5e567e767542423957b7c1d54a27e556bc27562a7b963ab91e3cacdf3a6a865cc2b03887aa01ef4abff296b125ae31db8c41e51077d35e0226167fbc3e3a4a7a41b6b4b7ea316a26c1e2bbc7d3b1182611defc3de6727a6439b4c381d187cfe5d0272765fb9ba364cd1ba3685ecba2f646cbb23f4711c1979de7ed4e642458437bf8f81914e900df72e00659c40038e78001f34ffff2184925c0f6dbe7e9451392d75fcdc59648678e3f0390419fcdf7ee48522736f5bb9a295110bad5dfecc5665287543daf95818c4d8ff0768f26022e9bbfbb2d1c911c5e6dde76746642397437c1d97a27e8d4bc27056a7b9f62b91d23acde5bca8678a6b03cec2a01847abfef74b1269971dbb0d9e511e8d35fd3061665a03e3b8bfa41cea4b7e72b6a279aa2bb90abb11deb11de531de6761e643a3e4381c137cfe7da272748bb9b96eccd1d44685e5782f6754fb2395691c1d62de7e63c64243c837bfa701914c200df87c0064f48003e9700012d9ffffa8e4924af36dbeb2145131bd75fa0a5964beb8e3f1310419e1df7ed3e52246135bb83e1511013d5dffda566648b543b6f1581a29d8febb08f2711ee9b9dd32d1e661c5f343e76617a423bd4b7c1a56a27eb62bc26a3aa7babcab91aa6acdeac2a866c7ab03c74aa01796abff4e2b12573b1dbe211e513bdd35fca661666b43e3c317a4181d4b7efe56a269362bbada3b11a8c11deb07de66a02643abfc381b127cff1dc2725e67b9be434cd1381685fcfe2f66693b23c2e11c17b3de7f91a6424e0c37bf3e819121300dfbda0064c8c00386e8001032fffe01c4927fe76dbc9394516dcd75e2885967aef8e3cb2904171adf7e20c5227c075bba7f9511c24d5de7b856674cf5439869581d02d8fe5fa8f2764ae9ba36b2d1ba31c5ecc1e76687e423af937c1c4da27e768bc2422ea7bfbb2b91911acdede0a86453eb03f612a0123dabffbc8b124a6f1dbec29e5147ad35f74c61659683e38e2fa41f3c4b7e9a76a270c22bba07bb11bf911dea4dde66b86643acf4381c697cfe82e2726fb3b9ba91ccd1ade685ec642f66837b23b0191c1a00de7ec00642680037bb000191a0000dec000066800003b0000011fffffe0924927edb6dba451451b75d75f19659660e38e3c0410417f7df7f9225224dbb5bb8511511f5dd5de9665666d43543c58158178fd8ff9048f24df6e9b85232d1f5c1c5e967e766d42423c57b7c1754a27f956bc24d62a7b863ab9103cacdffa6a8664c2b03b87aa01cf4abfe696b1242e31dbfc41e51277d35fc2261667bc3e3b4a7a4116b4b7fe316a2641e2bbb7d3b11a2611debc3de66a7a643ab4c381b187cff1d02725e5fb9bd364cd15a3685f8ba2f64ecbb2384711c1f79de7e94e6426d8437ba8f8191ae900deb2e00671c40039e78001d34fffe618492740f6db97e9451d92d75e8dc59670678e3a039041bfcdf7ea485226b6f5bbaa29511abad5deacc5666a87543aaf9581ac4d8fec768f26822e9bafbb2d1a911c5eadde766c66423c7437c1797a27f4d4bc25856a7b8f62b91f23acde9bca8670a6b039ec2a01e47abff374b1261971dbc0d9e517e8d35f9306164da03e3e8bfa412ea4b7fb2b6a251aa2bbe0abb113eb11de131de67e1e64393e4381e137cff3da2725c8bb9be6eccd1344685e1782f67d4fb23a5691c1b62de7ea3c6426bc837baa70191ac200dec7c0064748003f9700014d9ffff68e49262f36dbbb2145111bd75fe0a59653eb8e3e1310413e1df7e13e5227e135bb93e1511e13d5df3da5665c8b543e6f1581429d8ff7b08f2591ee9b8dd32d10661c5ff43e76497a423ed4b7c1456a27f762bc2623aa7bbbcab91ca6acde6c2a86747ab03974aa01d96abfe8e2b126f3b1dbb211e511bdd35e0a66167eb43e39317a41e1d4b7f3e56a261362bbbda3b11c8c11de707de64202643fbfc3819127cfeddc2724667b9bf434cd1981685f0fe2f65e93b23d2e11c15b3de7f51a642560c37be3e819141300df7da006548c003d6e8001632ffff41c49257e76dbd9394518dcd75ee8859672ef8e39b29041d1adf7e60c52274075bb97f9511e24d5df3b85665ccf5438869581f02d8fe9fa8f26e4ae9bb36b2d11a31c5e0c1e76407e423ff937c124da27fb68bc24a2ea7bebb2b91311acde1e0a867d3eb03a612a01c3dabfe7c8b12426f1dbfc29e5127ad35fb4c61651683e3de2fa4153c4b7f5a76a258c22bbd07bb115f911df64dde66386643bcf4381a697cfec2e27247b3b9bf91ccd14de685f8642f65037b23e0191c1400de7f800642500037be00019140000df8000065000003e0000013ffffffc9249266db6dbb451451175d75fd9659648e38e3f0410419f7df7ed2252245bb5bbf51151195dd5ded665664543543f58158198fd8fed048f245f6e9bf5232d195c1c5ed67e764542423f57b7c1954a27ed56bc24562a7bf63ab9123cacdfba6a864cc2b03e87aa012f4abffa96b124ae31dbec41e51477d35f8226164fbc3e384a7a41f6b4b7f2316a25c1e2bbe7d3b1142611df7c3de6627a643bb4c3811187cffdd0272665fb9bc364cd17a3685f4ba2f656cbb23d4711c1579de7f54e642558437bd8f81918e900def2e00669c4003ae78001b34fffea184926c0f6dbc7e9451792d75f4dc59658678e3d0390415fcdf7f648522636f5bbba29511cbad5de6cc5664287543faf95814c4d8ff8768f25022e9bdfbb2d18911c5eedde764466423f7437c1997a27f0d4bc26056a7bbf62b91123acdfdbca8648a6b03eec2a01447abff774b1259971dbd0d9e515e8d35f53061655a03e3d8bfa418ea4b7ef2b6a269aa2bbb0abb111eb11dfd31de6661e643c3e43818137cfefda272448bb9bf6eccd1944685ed782f6454fb23f5691c1962de7ee3c64273c837b9a701910c200de07c0067f48003c9700016d9fffe28e4927af36dbcb2145171bd75e20a5967beb8e39131041de1df7e53e52276135bba3e1511c13d5de7da566748b54396f1581e29d8ff3b08f2611ee9bbdd32d1a661c5eb43e76717a4239d4b7c1e56a27f362bc25a3aa7b8bcab91ea6acdf2c2a865c7ab03e74aa01396abffce2b12673b1dbc211e517bdd35f4a661656b43e3e317a4141d4b7f7e56a259362bb8da3b11e8c11df307de65a026438bfc381f127cfe9dc2726e67b9bc434cd1781685f4fe2f65693b23e2e11c13b3de7e11a6427e0c37b93e8191e1300df3da0065c8c003e6e8001432ffff81c4924fe76dbe9394512dcd75fa885964aef8e3eb2904131adf7fa0c5224c075bb87f9511024d5dffb856664cf543b869581102d8ffdfa8f2664ae9bc36b2d17a31c5f4c1e76587e4238f937c104da27ff68bc2522ea7bdbb2b91511acdf5e0a86553eb03d612a0163dabfe3c8b127a6f1dbcc29e5187ad35ef4c61669683e3ae2fa41b3c4b7f1a76a260c22bbc07bb117f911de24dde67b86643ccf43818697cff02e2725fb3b9b891ccd1ede685e4642f67837b2390191c1e00de7e400642780037b9000191e0000de40000678000039000001dfffffe8924926edb6dbc451451775d75f99659650e38e3e0410413f7df7e1225227dbb5bba511511b5dd5df1665665d43543e58158138fd8fe1048f27df6e9ba5232d1b5c1c5f167e765d42423e57b7c1354a27e156bc27d62a7ba63ab91c3cacde7a6a8674c2b03987aa010f4abffe96b1252e31dbdc41e51677d35f42261657bc3e3d4a7a4156b4b7f6316a2541e2bbd7d3b1162611de3c3de67a7a643cb4c3817187cff9d02724e5fb9bf364cd19a3685f0ba2f65ecbb23e4711c1379de7e14e6427d8437bc8f81916e900de32e00641c4003fe78001934fffee18492440f6dbf7e9451992d75f0dc59660678e3c0390417fcdf7e2485227b6f5bbca295116bad5de2cc5667a87543caf95816c4d8ff4768f25822e9b8fbb2d1e911c5f2dde765c66423e7437c1397a27fcd4bc24856a7bef62b91323acde1bca8640a6b03fec2a01247abffb74b1251971dbe0d9e513e8d35e1306167da03e3c8bfa416ea4b7e32b6a241aa2bb80abb11feb11de931de66e1e643b3e4381a137cfebda2726c8bb9bc6eccd1744685f9782f64d4fb2385691c1f62de7f23c6425bc837b8a70191ec200de47c006774800399700010d9ffffe8e49252f36dbdb2145151bd75f60a59663eb8e3c1310417e1df7f93e5224e135bbf3e1511213d5dfbda5664c8b54386f1581029d8fffb08f2491ee9bedd32d14661c5f743e76597a4238d4b7c1056a27ff62bc2523aa7bdbcab918a6acdeec2a86447ab03f74aa01996abff0e2b125f3b1dbd211e515bdd35f8a66164eb43e3f317a4121d4b7fbe56a251362bbdda3b1188c11def07de672026439bfc381d127cfe5dc2727667b9b9434cd1d81685e8fe2f66e93b23b2e11c11b3de7fd1a642660c37bc3e819181300defda006448c003f6e8001232ffffc1c49267e76dbb939451cdcd75e68859642ef8e3fb2904191adf7ee0c52244075bbf7f9511224d5dfbb85664ccf543e869581302d8fe1fa8f27e4ae9b936b2d1da31c5e8c1e76707e4239f937c1e4da27f368bc25a2ea7b8bb2b91f11acde9e0a866d3eb03c612a0183dabfefc8b12726f1db9c29e51e7ad35f34c61661683e3be2fa4113c4b7fda76a248c22bbf07bb119f911dee4dde673866439cf4381e697cfe42e27277b3b9b991ccd10de685e0642f64037b2380191c1000de7e000642400037b800019100000de00000640000038000001

private def bits (t : Nat) : Nat := (packed >>> (27 * (t % 1024))) % 2^27

private def allPhases (f : Nat → Bool) (base : Nat) : Nat → Bool
  | 0 => f base
  | n+1 => allPhases f base n && allPhases f (base + 2^n) n

private theorem allPhases_sound {f : Nat → Bool} : ∀ n base r,
    allPhases f base n = true → base ≤ r → r < base + 2^n → f r = true
  | 0, base, r, h, lo, hi => by
    have e : r = base := by omega
    subst r
    exact h
  | n+1, base, r, h, lo, hi => by
    simp only [allPhases, Bool.and_eq_true] at h
    have e : 2^(n+1) = 2^n + 2^n := by rw [Nat.pow_succ]; omega
    by_cases first : r < base + 2^n
    · exact allPhases_sound n base r h.1 lo first
    · exact allPhases_sound n (base+2^n) r h.2 (by omega) (by omega)

set_option maxRecDepth 8192 in
private theorem step_ok :
    allPhases (fun t => edgeTick (bits t) == bits (t+1)) 0 10 = true := by
  decide +kernel

private theorem bits_eq_state (t : Nat) : bits t = state t := by
  induction t with
  | zero => decide +kernel
  | succ t ih =>
    have h := allPhases_sound 10 0 (t%1024) step_ok (Nat.zero_le _) (Nat.mod_lt _ (by decide))
    have e : edgeTick (bits (t%1024)) = bits (t%1024+1) := beq_iff_eq.mp h
    have left : bits (t%1024) = bits t := by simp [bits]
    have right : bits (t%1024+1) = bits (t+1) := by
      unfold bits
      rw [show (t%1024+1)%1024 = (t+1)%1024 by omega]
    rw [left, right, ih] at e
    exact e.symm

private def scan (base target : Nat) : Nat → Nat → Nat → Nat → Bool
  | 0, _, u, v => if u = v then v != target else decide (target < v)
  | fuel+1, k, u, v =>
    if u = v then v != target
    else if target < v then true
    else
      let u' := if (bits (base+u)).testBit (k+1) then u else u+1
      let v' := if (bits (base+v)).testBit (k+1) then v else v+1
      scan base target fuel (k+1) u' v'

private theorem scan_excludes (base target : Nat) : ∀ fuel k u v,
    k+fuel ≤ 26 → arrival base k = base+u → arrival (base+1) k = base+v →
    scan base target fuel k u v = true →
    ∀ d, k ≤ d → ¬ FirstMeeting base (base+1) d (base+target) := by
  have finish (k u v : Nat) (a : arrival base k = base+u)
      (b : arrival (base+1) k = base+v) (h : u=v ∧ v≠target ∨ target<v) :
      ∀ d, k ≤ d → ¬ FirstMeeting base (base+1) d (base+target) := by
    rintro d hd ⟨_,row,first⟩
    rcases h with ⟨same,different⟩ | late
    · by_cases eq : k = d
      · subst d; omega
      · exact first k (by omega) (by omega)
    · have := arrival_mono_depth (base+1) hd
      omega
  intro fuel
  induction fuel with
  | zero =>
    intro k u v _ a b check
    apply finish k u v a b
    simp only [scan] at check
    split at check
    · exact Or.inl ⟨‹_›,by simpa using check⟩
    · exact Or.inr (of_decide_eq_true check)
  | succ fuel ih =>
    intro k u v bound a b check
    by_cases same : u = v
    · apply finish k u v a b
      exact Or.inl ⟨same,by simpa [scan,same] using check⟩
    by_cases late : target < v
    · exact finish k u v a b (Or.inr late)
    intro d hd fm
    by_cases eq : k = d
    · subst d
      exact same (by have := fm.1; omega)
    have within : k + 1 < 27 := by omega
    have aa : arrival base (k+1) =
        base + (if (bits (base+u)).testBit (k+1) then u else u+1) := by
      rw [arrival,a,←state_bit (base+u) (k+1) within,←bits_eq_state]
      split <;> simp [Nat.add_assoc]
    have bb : arrival (base+1) (k+1) =
        base + (if (bits (base+v)).testBit (k+1) then v else v+1) := by
      rw [arrival,b,←state_bit (base+v) (k+1) within,←bits_eq_state]
      split <;> simp [Nat.add_assoc]
    exact ih (k+1) _ _ (by omega) aa bb (by simpa only [scan,same,late,ite_false] using check)
      d (by omega) fm

private theorem scan_mod (base target : Nat) : ∀ fuel k u v,
    scan (base%1024) target fuel k u v = scan base target fuel k u v := by
  intro fuel
  induction fuel with
  | zero => intro k u v; simp [scan]
  | succ fuel ih =>
    intro k u v
    have color (m : Nat) : bits (base % 1024 + m) = bits (base + m) := by
      unfold bits
      rw [show (base%1024+m)%1024 = (base+m)%1024 by omega]
    simp only [scan, color, ih]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem scan_ok :
    allPhases (fun base => scan base 3 8 0 0 1 && scan base 10 26 0 0 1) 0 10 = true := by
  decide +kernel

/-- With launches in rows `a` and `a+1`, their first meeting can be in neither
row `a+3` nor row `a+10`. The lag convention counts their first common next-row
arrival from the later launch. -/
theorem no_first_meeting_lag_three_or_ten (a d : Nat) :
    ¬ FirstMeeting a (a+1) d (a+3) ∧ ¬ FirstMeeting a (a+1) d (a+10) := by
  have h := allPhases_sound 10 0 (a%1024) scan_ok (Nat.zero_le _) (Nat.mod_lt _ (by decide))
  simp only [Bool.and_eq_true, scan_mod] at h
  exact ⟨scan_excludes a 3 8 0 0 1 (by decide) (by simp [arrival]) (by simp [arrival])
            h.1 d (Nat.zero_le _),
         scan_excludes a 10 26 0 0 1 (by decide) (by simp [arrival]) (by simp [arrival])
            h.2 d (Nat.zero_le _)⟩

end Rule30StrikeLagCertificate
