/- Actual common high starting point chosen BEFORE the comparison
horizon. A fixed original closed Green cap includes every
literal transformed original arm at the fixed reference height,
both normalized model unit cap families, every terminal path
from a true original low cell G<r<=1, and all preimages of
target filled points under any true high original Q. The
same fixed source/target compact pair determines both a fixed
QC exterior patch threshold and fixed integer-twist support. -/
module
public import GeneralMultibrot.ActualB13FixedCollarQCExteriorPatch
public import GeneralMultibrot.ActualB13ChooseFixedPhysicalDeckTwist
public import GeneralMultibrot.ActualB13HighArmPath
public import GeneralMultibrot.ActualB13PhysicalCapFromRayPt
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.DynamicalBoettcherGlobal GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualB13LandedPathClass GeneralMultibrot.ActualAKLSHomotheticLogLift
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 3000000
local notation "I₁"=>Icc (0:ℝ) 1

theorem actual_high_arm_in_fixed_green_cap {d:ℕ}(hd:2≤d){c x:ℂ}
    (hc:c∈multibrotSet d)(hx:x∈filledJuliaSet d c)
    {H A₀ A W:ℝ}(hH:0<H)(hW:H≤W):
    MapsTo (highPhysicalArm hd c x H A₀ A) I₁ (physicalGreenCap d c W):=by
  intro t ht
  by_cases e:t=1
  · rw[e,highPhysicalArm,if_pos rfl]
    change greenPotential d c x≤W
    rw[greenPotential_zero_of_mem_filled hd hx]
    exact hH.le.trans hW
  · have ht':t<1:=lt_of_le_of_ne ht.2 e
    have hp:=actual_highLogArm_pos hH (A₀:=A₀) (A:=A) ht'
    have hEq:highPhysicalArm hd c x H A₀ A t=
      directPhysicalStrip hd c ((highLogArm H A₀ A t).re,(highLogArm H A₀ A t).im/(2*Real.pi)):=by
      rw[highPhysicalArm,if_neg e]
      dsimp[directPhysicalStrip,rayPt,phaseAngle]
      have hPi:2*Real.pi≠0:=by positivity
      rw[mul_div_cancel₀ _ hPi,ofReal_exp,←exp_add,re_add_im]
    change greenPotential d c (highPhysicalArm hd c x H A₀ A t)≤W
    rw[hEq,directPhysicalStrip_green hd hc hp]
    calc
      (highLogArm H A₀ A t).re=H*min 1 (2*(1-t)):=by simp[highLogArm,add_re,mul_re]
      _≤H*1:=mul_le_mul_of_nonneg_left (min_le_left _ _) hH.le
      _≤W:=by simpa using hW

theorem actual_rank_cap_in_fixed_green_cap {d:ℕ}(hd:2≤d){c x y:ℂ}
    (hc:c∈multibrotSet d)(hx:x∈filledJuliaSet d c)(hy:y∈filledJuliaSet d c)
    {s W A B:ℝ}(hs:0<s)(hW:s≤W):
    MapsTo (directPhysicalRankCap hd c x y A B s) I₁ (physicalGreenCap d c W):=by
  intro t ht
  rcases ht.1.eq_or_lt with e|hpos
  · have he:t=0:=e.symm
    subst t
    simp only[directPhysicalRankCap,if_pos rfl]
    change greenPotential d c x≤W
    rw[greenPotential_zero_of_mem_filled hd hx];exact hs.le.trans hW
  rcases ht.2.eq_or_lt with e|hlt
  · subst t
    simp only[directPhysicalRankCap,one_ne_zero,if_false,if_true]
    change greenPotential d c y≤W
    rw[greenPotential_zero_of_mem_filled hd hy];exact hs.le.trans hW
  have hP:=directCapPotential_mem ⟨hpos,hlt⟩
  change greenPotential d c (directPhysicalRankCap hd c x y A B s t)≤W
  rw[directPhysicalRankCap,if_neg hpos.ne',if_neg hlt.ne,directPhysicalStrip_green hd hc (mul_pos hs hP.1)]
  exact (mul_le_of_le_one_right hs.le hP.2.le).trans hW

structure FixedRankPatchControl {d:ℕ}(hd:2≤d)(a b a₀ b₀:ℂ)(Ja Jb:ℂ≃ₜℂ)(C:ℝ) where
  W:ℝ
  R:ℝ
  H₀:ℝ
  δ:ℝ
  hW:1≤W
  hH₀:0<H₀
  hH₀1:1≤H₀
  hH₀W:H₀≤W
  hδ:0<δ
  hBall:Ja '' physicalGreenCap d a 1⊆closedBall (0:ℂ) R
  origRef:R<‖Ja (directPhysicalStrip hd a (H₀,0))‖
  modelRef:R<‖directPhysicalStrip hd a₀ (δ,0)‖
  lowA:physicalGreenCap d a₀ C⊆Ja '' physicalGreenCap d a W
  lowB:physicalGreenCap d b₀ C⊆Jb '' physicalGreenCap d b W
  patch:∀F:ℂ≃ₜℂ,∀βF:NoWanderingDomains.BeltramiCoeff,
    NoWanderingDomains.IsQCAnalytic F βF→
    F '' (Ja '' physicalGreenCap d a W)⊆Jb '' physicalGreenCap d b W→
    ∃P:ℂ≃ₜℂ,∃βP:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic P βP∧EqOn P F (Ja '' physicalGreenCap d a W)∧
      ∀t≥δ,∀θ:ℝ,P (directPhysicalStrip hd a₀ (t,θ))=directPhysicalStrip hd b₀ (t,θ)
  twistLow:ℝ
  twistHigh:ℝ
  hTwLow:1<twistLow
  hTwHigh:twistLow<twistHigh
  hTwδ:twistHigh≤Real.exp δ
  twist:∀k:ℤ,∃T:ℂ≃ₜℂ,∃βT:NoWanderingDomains.BeltramiCoeff,
    NoWanderingDomains.IsQCAnalytic T βT∧
    EqOn T id (filledJuliaSet d b₀∪Jb '' physicalGreenCap d b W)∧
    ∃L:ℂ→ℂ,Continuous L∧(∀z,(L z).re=z.re)∧
      (∀z:ℂ,0<z.re→T (globalChi d hd b₀ (exp z))=globalChi d hd b₀ (exp (L z)))∧
      (∀z,‖exp z‖≤twistLow→L z=z-(k:ℂ)*angularDeck)∧
      (∀z,twistHigh≤‖exp z‖→L z=z)

theorem actual_fixed_rank_patch_control {d:ℕ}(hd:2≤d){a b a₀ b₀:ℂ}
    (ha:a∈multibrotSet d)(hb:b∈multibrotSet d)
    (ha₀:a₀∈multibrotSet d)(hb₀:b₀∈multibrotSet d)
    (Ja Jb:ℂ≃ₜℂ)(C:ℝ):
    Nonempty (FixedRankPatchControl hd a b a₀ b₀ Ja Jb C):=by
  let A₁:=Ja '' physicalGreenCap d a 1
  have hA₁:IsCompact A₁:=(actual_physical_green_cap_compact hd a 1).image Ja.continuous
  obtain ⟨R,hR⟩:=hA₁.isBounded.subset_closedBall (0:ℂ)
  obtain ⟨H₀,hH₀,hH₀1,hRef⟩:=actual_choose_outer_reference_point hd ha Ja 0 R 1
  have hCompactA:IsCompact (Ja.symm '' physicalGreenCap d a₀ C):=
    (actual_physical_green_cap_compact hd a₀ C).image Ja.symm.continuous
  have hCompactB:IsCompact (Jb.symm '' physicalGreenCap d b₀ C):=
    (actual_physical_green_cap_compact hd b₀ C).image Jb.symm.continuous
  obtain ⟨P,hP,hAP⟩:=actual_compact_inside_fixed_green_cap hd a hCompactA
  obtain ⟨Q,hQ,hBQ⟩:=actual_compact_inside_fixed_green_cap hd b hCompactB
  let W:=max H₀ (max P Q)
  have hW:1≤W:=hH₀1.trans (le_max_left _ _)
  let Ca:=Ja '' physicalGreenCap d a W
  let Cb:=Jb '' physicalGreenCap d b W
  have hCa:IsCompact Ca:=(actual_physical_green_cap_compact hd a W).image Ja.continuous
  have hCb:IsCompact Cb:=(actual_physical_green_cap_compact hd b W).image Jb.continuous
  have hCan:Ca.Nonempty:=⟨Ja 0,⟨0,by
    change greenPotential d a 0≤W
    rw[greenPotential_zero_of_mem_filled hd ha]
    exact zero_le_one.trans hW,rfl⟩⟩
  have hLowA:physicalGreenCap d a₀ C⊆Ca:=by
    intro z hz
    refine ⟨Ja.symm z,?_,Ja.apply_symm_apply z⟩
    exact (hAP (mem_image_of_mem _ hz)).trans ((le_max_left P Q).trans (le_max_right H₀ _))
  have hLowB:physicalGreenCap d b₀ C⊆Cb:=by
    intro z hz
    refine ⟨Jb.symm z,?_,Jb.apply_symm_apply z⟩
    exact (hBQ (mem_image_of_mem _ hz)).trans ((le_max_right P Q).trans (le_max_right H₀ _))
  obtain ⟨δ₁,hδ₁,hPatch⟩:=actual_fixed_normalized_exterior_QC_patch hd ha₀ hb₀ hCa hCb hCan
  obtain ⟨r,R',hr,hrR,hTw⟩:=actual_choose_fixed_physical_deck_twist hd hb₀ hCb
  obtain ⟨δ,hδ,hδGe,hδRef⟩:=actual_choose_outer_reference_point hd ha₀ (Homeomorph.refl ℂ)
    0 R (max δ₁ (Real.log R'))
  have hδ₁δ:δ₁≤δ:=(le_max_left _ _).trans hδGe
  have hR'pos:0<R':=(zero_lt_one.trans hr).trans hrR
  have hR'δ:R'≤Real.exp δ:=(Real.log_le_iff_le_exp hR'pos).1 ((le_max_right _ _).trans hδGe)
  refine ⟨⟨W,R,H₀,δ,hW,hH₀,hH₀1,le_max_left _ _,hδ,hR,hRef,
    by simpa using hδRef,hLowA,hLowB,?_,r,R',hr,hrR,hR'δ,hTw⟩⟩
  intro F βF hF hMap
  obtain ⟨P,βP,hQC,hEq,hHigh⟩:=hPatch F βF hF hMap
  exact ⟨P,βP,hQC,hEq,fun t ht=>hHigh t (hδ₁δ.trans ht)⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
