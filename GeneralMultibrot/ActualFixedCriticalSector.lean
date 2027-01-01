/-
True complementary characteristic inverse sector at a dividing fixed
point. Its opposite is exactly the unique large consecutive gap, contains
the actual critical point, and has actual characteristic image endpoints.
No symbolic sector transport or assumed cyclic labeling.
-/
module
public import GeneralMultibrot.ActualInverseSectorEveryVertex
public import GeneralMultibrot.ActualCFreeGapPullback
public import GeneralMultibrot.ActualFixedSectorComplements
@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.ActualCFreeGapPullback
open GeneralMultibrot.ActualInverseSectorEveryVertex GeneralMultibrot.ActualOldCriticalGate
open GeneralMultibrot.ActualFixedPortraitTransitive GeneralMultibrot.ActualFixedSectorComplements
noncomputable section
namespace GeneralMultibrot.ActualFixedCriticalSector
set_option maxHeartbeats 600000

/-- Exact critical gap and exact complementary inverse image sheet. -/
theorem actual_fixed_critical_gap_of_characteristic {d:ℕ} (hd:2≤d)
    {c b:ℂ} (hc:c∈multibrotSet d) (hFix:criticalIter d c b=b)
    (hRep:1<‖cycleMultiplier d c b 1‖)
    {A B:ℝ} (hG:NextGap (landingAngles d hd c b) A B) (hB1:B<A+1)
    (hcS:c∈gapSector hd c b A B) :
    ∃ α β:ℝ,NextGap (landingAngles d hd c b) β (α+1) ∧ β<α+1 ∧ α<β ∧
      1/(d:ℝ)<α+1-β ∧ β-α=(A+1-B)/(d:ℝ) ∧
      (phaseAngle β)^d=phaseAngle A ∧ (phaseAngle (α+1))^d=phaseAngle B ∧
      (0:ℂ)∈gapSector hd c b β (α+1) ∧
      gapSector hd c b α β=(closure (gapSector hd c b β (α+1)))ᶜ ∧
      BijOn (criticalIter d c) (gapSector hd c b α β) (gapSector hd c b B (A+1)) := by
  have hμ:cycleMultiplier d c b 1≠0 := norm_ne_zero_iff.1 ((zero_lt_one.trans hRep).ne')
  have hb0:b≠0 := by
    intro he
    exact hμ (by rw [cycleMultiplier_one,he,zero_pow (by omega),mul_zero])
  have hbc:b≠c := by
    intro he
    have he' : b^d=0 := by change b^d+c=b at hFix;rw [←he] at hFix;linear_combination hFix
    exact pow_ne_zero d hb0 he'
  let Θ:=landingAngles d hd c b
  have hAB:=hG.2.2.1
  have hA1:A+1∈Θ := by simpa only [Int.cast_one] using landingAngles_add_int hG.1 (1:ℤ)
  have hcW:c∉gapSector hd c b B (A+1) := by
    rw [opposite_sector_compl_closure hd hc hAB hB1 hG.1 hG.2.1]
    exact fun he=>he (subset_closure hcS)
  obtain ⟨j,g,hgc,hInv,hα,hβ,hImage,hBij⟩:=actual_inverse_sector_every_vertex hd hc hB1
    (show A+1<B+1 by linarith) hG.2.1 hA1 hbc hFix
    (by exact hcW)
  let α:ℝ:=(B+(j:ℝ))/d
  let β:ℝ:=(A+1+(j:ℝ))/d
  have hd0:0<(d:ℝ) := by positivity
  have hd2:2≤(d:ℝ) := by exact_mod_cast hd
  have hLen:β-α=(A+1-B)/(d:ℝ) := by dsimp [α,β];ring
  have hαβ:α<β := by linarith [div_pos (sub_pos.mpr hB1) hd0]
  have hβα:β<α+1 := by linarith [(div_lt_one hd0).2 (show A+1-B<(d:ℝ) by linarith)]
  have hPα:(phaseAngle α)^d=phaseAngle B := by
    rw [←phaseAngle_pow,show (d:ℝ)*α=B+j from by dsimp [α];field_simp,phaseAngle_add_int]
  have hPβ:(phaseAngle β)^d=phaseAngle A := by
    rw [←phaseAngle_pow,show (d:ℝ)*β=A+(j+1:ℤ) from by dsimp [β];push_cast;field_simp <;> ring,phaseAngle_add_int]
  obtain ⟨H,hH,hMono,hAdd⟩:=exists_actual_order_lift hd hc (p:=1)
    (show orbitPoint d c b 1=b from hFix) hμ
  have hCong (s:ℝ) (hs:s∈Θ):∃k:ℤ,H s=(d:ℝ)*s+k := by simpa only [pow_one] using (hH s hs).2
  obtain ⟨k,hk⟩:=hCong α hα
  obtain ⟨l,hl⟩:=hCong β hβ
  have hα1:α+1∈Θ := by simpa only [Int.cast_one] using landingAngles_add_int hα (1:ℤ)
  have hHα1:H (α+1)=H α+1 := by simpa only [Int.cast_one] using hAdd α hα (1:ℤ)
  have hHαβ:H α<H β := hMono hα hβ hαβ
  have hHβα:H β<H α+1 := hHα1 ▸ hMono hβ hα1 hβα
  have hDiff:H β-H α=A+1-B := by
    have hE:H β-H α-(A+1-B)=(l-k:ℤ) := by
      rw [hk,hl];push_cast
      have hhh: (d:ℝ)*(β-α)=A+1-B := by rw [hLen,mul_div_cancel₀ _ hd0.ne']
      linear_combination hhh
    have hleft:(-1:ℝ)<((l-k:ℤ):ℝ) := by rw [←hE];linarith
    have hright:((l-k:ℤ):ℝ)<1 := by rw [←hE];linarith
    have hli:(-1:ℤ)<l-k:=by exact_mod_cast hleft
    have hri:l-k<(1:ℤ):=by exact_mod_cast hright
    rw [show l-k=0 by omega,Int.cast_zero] at hE
    linarith
  have hHA:phaseAngle (H α)=phaseAngle B := by rw [hk,phaseAngle_add_int,phaseAngle_pow,hPα]
  obtain ⟨v,hv⟩:=phaseAngle_eq_iff.mp hHA
  have hHB:H β=A+1+(v:ℝ) := by linarith
  have hCritGap:NextGap Θ β (α+1) := by
    refine ⟨hβ,hα1,hβα,by linarith,?_⟩
    intro θ hθ hθI
    have hθH:(H θ)-(v:ℝ)-1∈Θ := by
      have hh:=landingAngles_add_int (hH θ hθ).1 (-v-1)
      convert hh using 1 <;> push_cast <;> ring
    have h1:=hMono hβ hθ hθI.1
    have h2:=hMono hθ hα1 hθI.2
    rw [hHB] at h1
    rw [hHα1,hv] at h2
    exact hG.2.2.2.2 _ hθH ⟨by linarith,by linarith⟩
  have hBig:1/(d:ℝ)<α+1-β := by
    have hnum: (d:ℝ)*(β-α)=A+1-B := by rw [hLen,mul_div_cancel₀ _ hd0.ne']
    apply (div_lt_iff₀ hd0).2
    nlinarith only [hnum,hd2,hAB]
  have h0K:(0:ℂ)∈filledJuliaSet d c := (mem_multibrotSet_iff_zero_mem_filled d c).mp hc
  have hαL:Tendsto (fun t=>physicalStrip hd c (t,α)) (𝓝[>] 0) (𝓝 b) := by simp only [physicalStrip_eq_angle_ray];exact hα
  have hβL:Tendsto (fun t=>physicalStrip hd c (t,β)) (𝓝[>] 0) (𝓝 b) := by simp only [physicalStrip_eq_angle_ray];exact hβ
  obtain ⟨_,_,hDi,hCov,_,_⟩:=dynamical_ray_pair_two_components hd hc hαβ hβα hαL hβL
  have hLine:=actual_closed_pair_line hd hc hαL hβL
  have h0G:(0:ℂ)∉actualClosedRay hd c α b∪actualClosedRay hd c β b := by
    intro he
    have h0: (0:ℂ)∈filledJuliaSet d c∩(actualClosedRay hd c α b∪actualClosedRay hd c β b) := ⟨h0K,he⟩
    rw [hLine.2] at h0
    exact hb0 (mem_singleton_iff.1 h0).symm
  have h0U:(0:ℂ)∉gapSector hd c b α β := by
    intro he
    have h:=hBij.mapsTo he
    rw [show criticalIter d c 0=c from by simp [criticalIter,zero_pow (by omega:d≠0)]] at h
    exact hcW h
  have h0C:(0:ℂ)∈gapSector hd c b β (α+1) := by
    rw [opposite_sector_eq hd c b α β]
    have h0Union:(0:ℂ)∈gapSector hd c b α β ∪ connectedComponentIn
        (actualClosedRay hd c α b∪actualClosedRay hd c β b)ᶜ (physicalStrip hd c (1,(β+α+1)/2)) :=
      hCov.symm ▸ h0G
    exact h0Union.resolve_left h0U
  have hOpp:=opposite_sector_compl_closure hd hc hβα (show α+1<β+1 by linarith) hβ hα1
  have hShift:=gapSector_int_shift hd c b α β (1:ℤ)
  rw [Int.cast_one] at hShift
  rw [hShift] at hOpp
  have hPα1:(phaseAngle (α+1))^d=phaseAngle B := by
    rw [show phaseAngle (α+1)=phaseAngle α by simpa only [Int.cast_one] using phaseAngle_add_int α (1:ℤ),hPα]
  exact ⟨α,β,hCritGap,hβα,hαβ,hBig,hLen,hPβ,hPα1,h0C,hOpp,hBij⟩

end GeneralMultibrot.ActualFixedCriticalSector
