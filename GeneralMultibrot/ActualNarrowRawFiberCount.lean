/- Physical degree count in the value-phase raw return for every
characteristic wake point, before assuming trapped critical orbit or
straightening. This fixes the number of genuine high angular strips. -/
module
public import GeneralMultibrot.ActualBackwardSectorChain
public import GeneralMultibrot.ActualReturnDegree
public import GeneralMultibrot.ActualRayStripPullback
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.ActualBackwardSectorChain GeneralMultibrot.ActualReturnDegree
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.PolynomialCovering
namespace GeneralMultibrot.ActualNarrowRawFiberCount
set_option maxHeartbeats 1300000

/-- The actual raw return has d distinct preimages in the selected
component over every target w≠c. The critical point is in the LAST
one of the n physical phases, not an assumed symbolic return. -/
theorem actual_value_raw_fiber_natCard {d n:ℕ}(hd:2≤d)(hn:0 < n){c β:ℂ}
    {V:Set ℂ}(hVo:IsOpen V)(hVc:IsPreconnected V)(hVb:Bornology.IsBounded V)
    (hcV:c∈V)(hβV:β∈V)(hβ:(criticalIter d c)^[n] β=β)
    (hTail:InjOn ((criticalIter d c)^[n-1]) (backwardSource d c n 0 V β))
    {w:ℂ}(hw: w∈V)(hwc:w≠c):
    Nat.card {z:ℂ // z∈backwardSource d c n 0 V β∧(criticalIter d c)^[n] z=w}=d:=by
  let f:=criticalIter d c
  let W:=backwardSource d c n 0 V β
  have hW: f^[n-1] '' W=f⁻¹' V:=by
    have hI:=backwardSource_image (n:=n) (k:=0) hd c β hVo hVb hβ hβV (n-1) (by omega)
    have h0:n-(n-1)=1:=by omega
    have hBase:(f^[n-1] β)∈f⁻¹' V:=by
      change f (f^[n-1] β)∈V
      rw [←iterate_succ_apply' f (n-1) β,show (n-1).succ=n by omega,hβ]
      exact hβV
    have hCc:connectedComponentIn (f⁻¹' V) (f^[n-1] β)=f⁻¹' V:=subset_antisymm (connectedComponentIn_subset _ _)
      ((critical_preimage_connected hd c hVo hVc hcV).subset_connectedComponentIn hBase subset_rfl)
    change f^[n-1] '' W=connectedComponentIn (f^[n-(0+(n-1))] ⁻¹' V) (f^[0+(n-1)] β) at hI
    rw [Nat.zero_add,h0,iterate_one,hCc] at hI
    exact hI
  have hComp(z:ℂ):f (f^[n-1] z)=f^[n] z:=by rw [←iterate_succ_apply' f (n-1) z,show (n-1).succ=n by omega]
  let e:{z:ℂ // z∈W∧f^[n] z=w} → {u:ℂ // f u=w}:=fun z=>⟨f^[n-1] z.val,by rw [hComp,z.2.2]⟩
  have hInj:Injective e:=by
    intro z z' he
    exact Subtype.ext (hTail z.2.1 z'.2.1 (congrArg Subtype.val he))
  have hSurj:Surjective e:=by
    intro u
    have hu:u.val∈f⁻¹' V:=by change f u.val∈V;rw [u.2];exact hw
    rw [←hW] at hu
    obtain ⟨z,hz,he⟩:=hu
    have hzF:f^[n] z=w:=by rw [←hComp,he,u.2]
    exact ⟨⟨z,hz,hzF⟩,Subtype.ext he⟩
  exact (Nat.card_congr (Equiv.ofBijective e ⟨hInj,hSurj⟩)).trans (criticalIter_fiber_natCard d (by omega) c w hwc)

/-- One literal high sample of every angular inverse strip. -/
def highLift {d:ℕ}(hd:2≤d)(c:ℂ)(n:ℕ)(s θ:ℝ)(j:Fin (d^n)):ℂ:=
  physicalStrip hd c (s/(d:ℝ)^n,(θ+j.val)/(d:ℝ)^n)

lemma highLift_return {d n:ℕ}(hd:2≤d){c:ℂ}(hc:c∈multibrotSet d){s θ:ℝ}(hs:0 < s)(j:Fin (d^n)):
    (criticalIter d c)^[n] (highLift hd c n s θ j)=physicalStrip hd c (s,θ):=by
  have hd0:0<(d:ℝ)^n:=by positivity
  rw [highLift,physicalStrip_iterate hd hc (by change 0 < s/(d:ℝ)^n;positivity)]
  apply (physicalStrip_fibers hd hc (by change 0<(d:ℝ)^n*(s/(d:ℝ)^n);positivity) hs).2
  refine ⟨by dsimp;field_simp,⟨-((j.val:ℕ):ℤ),?_⟩⟩
  dsimp;push_cast;field_simp;ring

lemma highLift_injective {d n:ℕ}(hd:2≤d){c:ℂ}(hc:c∈multibrotSet d){s θ:ℝ}(hs:0 < s):
    Injective (highLift hd c n s θ):=by
  intro i j he
  have hd0:0<(d:ℝ)^n:=by positivity
  obtain ⟨_,k,hk⟩:=(physicalStrip_fibers hd hc (by change 0 < s/(d:ℝ)^n;positivity)
    (by change 0 < s/(d:ℝ)^n;positivity)).1 he
  change (θ+j.val)/(d:ℝ)^n=(θ+i.val)/(d:ℝ)^n+k at hk
  have hi:(i.val:ℝ) < (d:ℝ)^n:=by exact_mod_cast i.isLt
  have hj:(j.val:ℝ) < (d:ℝ)^n:=by exact_mod_cast j.isLt
  have hi0:0≤(i.val:ℝ):=by positivity
  have hj0:0≤(j.val:ℝ):=by positivity
  have hEq:(j.val:ℝ)=(i.val:ℝ)+(k:ℝ)*(d:ℝ)^n:=by field_simp at hk;nlinarith
  have hkl:(-1:ℝ) < k:=by
    by_contra! h
    have hh:=mul_le_mul_of_nonneg_right h hd0.le
    nlinarith
  have hkr:(k:ℝ) < 1:=by
    by_contra! h
    have hh:=mul_le_mul_of_nonneg_right h hd0.le
    nlinarith
  have hk0:k=0:=by
    have hL:(-1:ℤ) < k:=by exact_mod_cast hkl
    have hR:k < 1:=by exact_mod_cast hkr
    omega
  rw [hk0,Int.cast_zero,zero_mul,add_zero] at hEq
  exact Fin.ext (by exact_mod_cast hEq.symm)

/-- Exactly d of the d^n literal high strip labels enter the selected
marked component, at every target sample in V. The label set is not
assumed in advance and no binary count has been inserted. -/
theorem actual_selected_high_lifts_card {d n:ℕ}(hd:2≤d)(hn:0 < n){c β:ℂ}(hc:c∈multibrotSet d)
    {V:Set ℂ}(hVo:IsOpen V)(hVc:IsPreconnected V)(hVb:Bornology.IsBounded V)
    (hcV:c∈V)(hβV:β∈V)(hβ:(criticalIter d c)^[n] β=β)
    (hTail:InjOn ((criticalIter d c)^[n-1]) (backwardSource d c n 0 V β))
    {s θ:ℝ}(hs:0 < s)(hw:physicalStrip hd c (s,θ)∈V):
    Nat.card {j:Fin (d^n) // highLift hd c n s θ j∈backwardSource d c n 0 V β}=d:=by
  let w:=physicalStrip hd c (s,θ)
  let W:=backwardSource d c n 0 V β
  have hG:greenPotential d c w=s:=physicalStrip_green hd hc hs
  have hAvoid:w∉criticalValueSet d c n:=by
    apply not_mem_criticalValueSet_iff.2
    intro i hi hin he
    have h0:greenPotential d c (criticalOrbit d c i)=0:=by
      rw [criticalOrbit,greenPotential_iterate d hd,greenPotential_zero_of_mem hd hc,mul_zero]
    rw [he,h0] at hG;linarith
  have hne:w≠c:=by
    have hh:=not_mem_criticalValueSet_iff.1 hAvoid 1 one_pos hn
    rwa [criticalOrbit_one_of_pos (by omega:0 < d) c] at hh
  let e:=fun j:Fin (d^n)=> (⟨highLift hd c n s θ j,highLift_return hd hc hs j⟩:{z:ℂ//(criticalIter d c)^[n] z=w})
  have hBij:Bijective e:=iterate_marked_bijective (by omega:0 < d) n (by simp) c w hAvoid _ _ (highLift_injective hd hc hs)
  let E: {j:Fin (d^n) // highLift hd c n s θ j∈W} → {z:ℂ//z∈W∧(criticalIter d c)^[n] z=w}:=
    fun j=>⟨highLift hd c n s θ j.val,j.2,highLift_return hd hc hs j.val⟩
  have hInj:Injective E:=by intro i j he;exact Subtype.ext (highLift_injective hd hc hs (congrArg Subtype.val he))
  have hSurj:Surjective E:=by
    intro z
    obtain ⟨j,hj⟩:=hBij.2 ⟨z.val,z.2.2⟩
    have he:highLift hd c n s θ j=z.val:=congrArg Subtype.val hj
    exact ⟨⟨j,he.symm ▸ z.2.1⟩,Subtype.ext he⟩
  exact (Nat.card_congr (Equiv.ofBijective E ⟨hInj,hSurj⟩)).trans
    (actual_value_raw_fiber_natCard hd hn hVo hVc hVb hcV hβV hβ hTail hw hne)

end GeneralMultibrot.ActualNarrowRawFiberCount
