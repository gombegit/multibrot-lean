/- Instantiate exact gap loop factorization for genuine raw
forward ranks, including every unwrapped real forward angle.
Every intermediate mark is preperiodic and avoids the full
positive orbit. The remaining reference loops are explicit
differences of two genuine high arms on the adjacent mark. -/
module
public import GeneralMultibrot.ActualB13ExactRankGapLoopFactorization
public import GeneralMultibrot.ActualB13FiniteGlobalDividerBridges
public import GeneralMultibrot.ActualB13PostcriticalAvoidanceCore
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualB13LandedPathClass
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.RepellingLandingMotion
namespace GeneralMultibrot.ActualNormalizedFilledEnd
local notation "I₁"=>Icc (0:ℝ) 1
local notation "I₀"=>Ico (0:ℝ) 1
set_option maxHeartbeats 4500000

theorem actual_append_vs_capChain_class
    {O:Set ℂ}{k:ℕ}{p:ℂ}(x:ℕ→ℂ)(C:ℕ→ℝ→ℂ){H:ℝ→ℂ}
    (G:FullPath O p (x 0) H)(hC:∀j<k,FullPath O (x j) (x (j+1)) (C j)):
    Lnd O (appendLiteralPath H C k) (join H (capChain (x 0) C k)):=by
  have hx:x 0∈O:=G.2.2.2 ▸ G.2.1 oI
  have hHead:∀j≤k,FullPath O p (x j) (appendLiteralPath H C j):=by
    intro j
    induction j with
    | zero=>intro _;exact G
    | succ j ih=>intro hj;exact (ih (by omega)).cat (hC j (by omega))
  have hChain:∀j≤k,FullPath O (x 0) (x j) (capChain (x 0) C j):=by
    intro j hj
    exact actual_cap_chain_full_path x C hx (fun m hm=>hC m (hm.trans_le hj))
  have hClass:∀j≤k,Lnd O (appendLiteralPath H C j) (join H (capChain (x 0) C j)):=by
    intro j
    induction j with
    | zero=>intro _;exact (actual_full_right_const G).symm
    | succ j ih=>
      intro hj
      have hjk:j<k:=by omega
      have hA: Lnd O (appendLiteralPath H C (j+1))
          (join (join H (capChain (x 0) C j)) (C j)):=
        (ih hjk.le).cat (hC j hjk).refl_class
          ((hHead j hjk.le).2.2.2.trans (hC j hjk).2.2.1.symm)
      exact hA.trans (actual_landed_concat_assoc G (hChain j hjk.le) (hC j hjk).asLanded)
  exact hClass k le_rfl

/-- Full high arms at safe preperiodic vertices. -/
theorem actual_safe_high_arm_full {d:ℕ}(hd:2≤d){c x:ℂ}(hc:c∈multibrotSet d)
    {H A₀ A:ℝ}(hH:0<H)(hA:A∈landingAngles d hd c x)
    (hx:x∉positivePostcritical d c):
    FullPath (positivePostcritical d c)ᶜ (directPhysicalStrip hd c (H,A₀)) x
      (highPhysicalArm hd c x H A₀ A):=by
  have P:=actual_high_physical_arm_path hd hc hH (A₀:=A₀) hA
  refine ⟨P.1,?_,P.2.2⟩
  intro t ht
  rcases ht.2.eq_or_lt with e|e
  · rw[e,P.2.2.2];exact hx
  · exact P.2.1 ⟨ht.1,e⟩

theorem actual_forward_rank_cap_high_gap_class {d P e:ℕ}{hd:2≤d}{c a:ℂ}
    (hc:c∈RepellingInfinite d)(hP:0<P)(ha:(criticalIter d c)^[P] a=a)
    {A B H:ℝ}{Q W:Set ℂ}(R:RawRankCensus hd c P a A B H Q W)
    (hCyc:∀j,R.w j=R.v (rankSuccessor hd j))
    (k:Fin d){z:ℂ}{α s H₀ A₀:ℝ}(hs:0<s)(hH₀:0<H₀)
    (hα:α∈landingAngles d hd c z)
    (hz:(criticalIter d c)^[e] z∉positivePostcritical d c):
    let f:ℂ→ℂ:=(criticalIter d c)^[e]
    let p:=directPhysicalStrip hd c (H₀,A₀)
    let L(j:ℕ):ℝ→ℂ:=if hj:j<d then highPhysicalArm hd c (f (R.v ⟨j,hj⟩)) H₀ A₀ ((d:ℝ)^e*R.Uall ⟨j,hj⟩) else fun _=>p
    let M(j:ℕ):ℝ→ℂ:=if hj:j<d then highPhysicalArm hd c (f (R.w ⟨j,hj⟩)) H₀ A₀ ((d:ℝ)^e*R.Vall ⟨j,hj⟩) else fun _=>p
    let β:=f∘actual_rank_partial_bridge R k z α s
    let gap:=fun j=>join (M j) (reversePath (L (j+1)))
    Lnd (positivePostcritical d c)ᶜ
      (join (L 0) β)
      (join (capChain p gap k.val) (highPhysicalArm hd c (f z) H₀ A₀ ((d:ℝ)^e*α))):=by
  intro f p L M β gap
  let O:=(positivePostcritical d c)ᶜ
  let x(j:ℕ):ℂ:=if hj:j<d then f (R.v ⟨j,hj⟩) else p
  let Cbase(j:ℕ):ℝ→ℂ:=if hj:j<d then directPhysicalRankCap hd c
    (R.v ⟨j,hj⟩) (R.w ⟨j,hj⟩) (R.Uall ⟨j,hj⟩) (R.Vall ⟨j,hj⟩) s else fun _=>a
  let C (j:ℕ):ℝ→ℂ:=f∘Cbase j
  let Pbase:=directPhysicalRankCap hd c (R.v k) z (R.Uall k) α s
  let Part:=f∘Pbase
  let Htarget:=highPhysicalArm hd c (f z) H₀ A₀ ((d:ℝ)^e*α)
  have hv(j:Fin d):(criticalIter d c)^[P] (R.v j)=a:=by
    have H:(R.v j)∈{w|w∈Q∧(criticalIter d c)^[P] w=a}:=R.vFiber ▸ mem_range_self j
    exact H.2
  have hvSafe(j:Fin d):f (R.v j)∈O:=actual_raw_rank_forward_safe hc hP ha (hv j) e
  have hwSafe(j:Fin d):f (R.w j)∈O:=hCyc j ▸ hvSafe (rankSuccessor hd j)
  have hnext(j:ℕ)(hj:j<k.val):rankSuccessor hd ⟨j,hj.trans k.isLt⟩=⟨j+1,by have:=k.isLt;omega⟩:=
    Fin.ext (Nat.mod_eq_of_lt (show j+1<d from Nat.lt_of_le_of_lt hj k.isLt))
  have hNextEq(j:ℕ)(hj:j<k.val):f (R.w ⟨j,hj.trans k.isLt⟩)=x (j+1):=by
    rw[hCyc,hnext j hj]
    simp[x,show j+1<d by have:=k.isLt;omega]
  have hL(j:ℕ)(hj:j≤k.val):FullPath O p (x j) (L j):=by
    have hD:j<d:=hj.trans_lt k.isLt
    simpa[x,L,hD] using actual_safe_high_arm_full hd hc.1 hH₀ (A₀:=A₀)
      (GeneralMultibrot.ActualRawStripNesting.actual_ray_shift_lands (k:=e) hd hc.1 (R.vLand ⟨j,hD⟩)) (hvSafe ⟨j,hD⟩)
  have hM(j:ℕ)(hj:j<k.val):FullPath O p (x (j+1)) (M j):=by
    have hD:j<d:=hj.trans k.isLt
    have h:=actual_safe_high_arm_full hd hc.1 hH₀ (A₀:=A₀)
      (GeneralMultibrot.ActualRawStripNesting.actual_ray_shift_lands (k:=e) hd hc.1 (R.wLand ⟨j,hD⟩)) (hwSafe ⟨j,hD⟩)
    rw [←hNextEq j hj]
    simpa[M,hD] using! h
  have hC(j:ℕ)(hj:j<k.val):FullPath O (x j) (x (j+1)) (C j):=by
    have hD:j<d:=hj.trans k.isLt
    let u:Fin d:=⟨j,hD⟩
    have H:=actual_direct_rank_cap_full_path hd hc.1
      (GeneralMultibrot.ActualRawStripNesting.actual_ray_shift_lands (k:=e) hd hc.1 (R.vLand u))
      (GeneralMultibrot.ActualRawStripNesting.actual_ray_shift_lands (k:=e) hd hc.1 (R.wLand u))
      (mul_pos (pow_pos (show (0:ℝ)<d by positivity) e) hs)
      (actual_positive_postcritical_in_filled hd hc.1) (hvSafe u) (hwSafe u)
    have hE:EqOn (C j) (directPhysicalRankCap hd c (f (R.v u)) (f (R.w u))
      ((d:ℝ)^e*R.Uall u) ((d:ℝ)^e*R.Vall u) ((d:ℝ)^e*s)) I₁:=by
      intro t ht
      simpa[C,Cbase,hD,u,f] using actual_direct_physical_rank_cap_forward hd hc.1 (x:=R.v u) (y:=R.w u) (A:=R.Uall u) (B:=R.Vall u) hs e t ht
    have H':FullPath O (f (R.v u)) (f (R.w u)) (C j):=
      ⟨H.1.congr hE,fun t ht=>(hE ht).symm ▸ H.2.1 ht,(hE zI).trans H.2.2.1,(hE oI).trans H.2.2.2⟩
    simpa[x,u,hD,hNextEq j hj] using H'
  have hRel(j:ℕ)(hj:j<k.val):Lnd O (C j) (join (reversePath (L j)) (M j)):=by
    have hD:j<d:=hj.trans k.isLt
    let u:Fin d:=⟨j,hD⟩
    have hLA:=GeneralMultibrot.ActualRawStripNesting.actual_ray_shift_lands (k:=e) hd hc.1 (R.vLand u)
    have hLB:=GeneralMultibrot.ActualRawStripNesting.actual_ray_shift_lands (k:=e) hd hc.1 (R.wLand u)
    obtain ⟨G,Gc,G0,G1,Gf,Gm⟩:=actual_direct_physical_rank_cap_height_homotopy hd hc.1 hLA hLB
      (mul_pos (pow_pos (show (0:ℝ)<d by positivity) e) hs) one_pos
      (actual_positive_postcritical_in_filled hd hc.1) (hvSafe u) (hwSafe u)
    have hH:Lnd O
        (directPhysicalRankCap hd c (f (R.v u)) (f (R.w u)) ((d:ℝ)^e*R.Uall u)
          ((d:ℝ)^e*R.Vall u) ((d:ℝ)^e*s))
        (directPhysicalRankCap hd c (f (R.v u)) (f (R.w u)) ((d:ℝ)^e*R.Uall u)
          ((d:ℝ)^e*R.Vall u) 1):=by
      refine ⟨G,Gc,fun w hw=>Gm w ⟨hw.1,landed_sub hw.2⟩,fun t ht=>⟨G0 t ht,G1 t ht⟩,?_⟩
      intro r hr;simpa[directPhysicalRankCap] using Gf r hr
    have hA:=actual_high_arms_relative_cap hd hc.1 (hvSafe u) hH₀ (A₀:=A₀) hLA hLB
    refine (hH.trans hA.symm).congr ?_ ?_
    · intro t ht
      simpa[C,Cbase,hD,u,f] using (actual_direct_physical_rank_cap_forward hd hc.1 (x:=R.v u) (y:=R.w u) (A:=R.Uall u) (B:=R.Vall u) hs e t ht).symm
    · intro t ht
      simp[L,M,hD,u,f]
  have hTarget:FullPath O p (f z) Htarget:=
    actual_safe_high_arm_full hd hc.1 hH₀ (A₀:=A₀) (GeneralMultibrot.ActualRawStripNesting.actual_ray_shift_lands (k:=e) hd hc.1 hα) hz
  have hPartA:=GeneralMultibrot.ActualRawStripNesting.actual_ray_shift_lands (k:=e) hd hc.1 (R.vLand k)
  have hPartB:=GeneralMultibrot.ActualRawStripNesting.actual_ray_shift_lands (k:=e) hd hc.1 hα
  have hPartE:EqOn Part (directPhysicalRankCap hd c (f (R.v k)) (f z)
      ((d:ℝ)^e*R.Uall k) ((d:ℝ)^e*α) ((d:ℝ)^e*s)) I₁:=by
    intro t ht
    exact actual_direct_physical_rank_cap_forward hd hc.1 hs e t ht
  have hPart:FullPath O (x k.val) (f z) Part:=by
    have HH:=actual_direct_rank_cap_full_path hd hc.1 hPartA hPartB
      (mul_pos (pow_pos (show (0:ℝ)<d by positivity) e) hs) (actual_positive_postcritical_in_filled hd hc.1) (hvSafe k) hz
    have H':FullPath O (f (R.v k)) (f z) Part:=
      ⟨HH.1.congr hPartE,fun t ht=>hPartE ht ▸ HH.2.1 ht,(hPartE zI).trans HH.2.2.1,(hPartE oI).trans HH.2.2.2⟩
    simpa[x,k.isLt] using H'
  obtain ⟨G,Gc,G0,G1,Gf,Gm⟩:=actual_direct_physical_rank_cap_height_homotopy hd hc.1 hPartA hPartB
      (mul_pos (pow_pos (show (0:ℝ)<d by positivity) e) hs) one_pos
      (actual_positive_postcritical_in_filled hd hc.1) (hvSafe k) hz
  have hH:Lnd O
        (directPhysicalRankCap hd c (f (R.v k)) (f z) ((d:ℝ)^e*R.Uall k) ((d:ℝ)^e*α) ((d:ℝ)^e*s))
        (directPhysicalRankCap hd c (f (R.v k)) (f z) ((d:ℝ)^e*R.Uall k) ((d:ℝ)^e*α) 1):=by
    refine ⟨G,Gc,fun w hw=>Gm w ⟨hw.1,landed_sub hw.2⟩,fun t ht=>⟨G0 t ht,G1 t ht⟩,?_⟩
    intro r hr;simpa[directPhysicalRankCap] using Gf r hr
  have hLast:Lnd O Part (join (reversePath (L k.val)) Htarget):=by
    refine (hH.trans (actual_high_arms_relative_cap hd hc.1 (hvSafe k) hH₀ (A₀:=A₀) hPartA hPartB).symm).congr
      (fun t ht=>(hPartE ht).symm) ?_
    intro t ht
    simp[L,k.isLt,Htarget,f]
  have hMain:=actual_ordered_rank_caps_with_gap_loops x L M C
    ((hL 0 (Nat.zero_le _)).2.2.1 ▸ (hL 0 (Nat.zero_le _)).2.1 zI)
    hL hM hC hRel hTarget hPart hLast
  have hJoin:=actual_append_vs_capChain_class x C (hL 0 (Nat.zero_le _)) hC
  have hChain:FullPath O (x 0) (x k.val) (capChain (x 0) C k.val):=
    actual_cap_chain_full_path x C ((hL 0 (Nat.zero_le _)).2.2.2 ▸ (hL 0 (Nat.zero_le _)).2.1 oI) hC
  have hJoinEnd:appendLiteralPath (L 0) C k.val 1=Part 0:=by
    rw[hJoin.ends.2,join_one,hChain.2.2.2,hPart.2.2.1]
  have hAssoc:=actual_landed_concat_assoc (hL 0 (Nat.zero_le _)) hChain hPart.asLanded
  have hE:=((hJoin.cat hPart.refl_class hJoinEnd).trans hAssoc).symm.trans hMain
  have hx0:x 0=f a:=by simp[x,R.v0,show 0<d by omega]
  rw[hx0,←capChain_comp] at hE
  refine hE.congr ?_ (fun _ _=>rfl)
  intro t ht
  unfold β actual_rank_partial_bridge
  change join (L 0) (join (f∘capChain a Cbase k.val) Part) t=join (L 0)
    (f∘join (capChain a Cbase k.val) Pbase) t
  rw[comp_join_eq]

end GeneralMultibrot.ActualNormalizedFilledEnd
