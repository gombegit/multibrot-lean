/- Physical paired cap-class comparison in the two normalized
model planes using exclusively the ORIGINAL finite ray motion
and its marked return-index dictionary. The normalized pair
need not be assumed indistinguishable. -/
module
public import GeneralMultibrot.ActualB13CommonRankCapClasses
public import GeneralMultibrot.ActualB13SelectedReturnPunctures
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualB13LandedPathClass
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 1900000

theorem actual_paired_normalized_selected_rank_cap_classes {d n M:ℕ}(hd:2≤d)(hn:0<n)
    {a b a₀ b₀ x y x' y':ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)
    (Ja Jb Q:ℂ≃ₜℂ)
    (hMa:∀k:ℕ,Ja (criticalOrbit d a (n*k))=criticalOrbit d a₀ k)
    (hMb:∀k:ℕ,Jb (criticalOrbit d b (n*k))=criticalOrbit d b₀ k)
    (hQ:∀k∈Icc (1:ℕ) M,Q (criticalOrbit d a (n*k))=criticalOrbit d b (n*k))
    {A B U V U' V' H:ℝ}
    (hA:A∈landingAngles d hd a x)(hB:B∈landingAngles d hd a y)
    (hA':A∈landingAngles d hd b x')(hB':B∈landingAngles d hd b y')
    (hx:x∉positivePostcritical d a)(hy:y∉positivePostcritical d a)
    (hx':x'∉positivePostcritical d b)(hy':y'∉positivePostcritical d b)
    (hRayA:∀t≥0,Q (directLandedPhysicalRay hd a x A t)=directLandedPhysicalRay hd b x' A t)
    (hRayB:∀t≥0,Q (directLandedPhysicalRay hd a y B t)=directLandedPhysicalRay hd b y' B t)
    (hOuter:∀t≥H,∀θ:ℝ,Q (directPhysicalStrip hd a (t,θ))=directPhysicalStrip hd b (t,θ))
    (hClassA:Lnd (positivePostcritical d a₀)ᶜ
      (Ja∘directPhysicalRankCap hd a x y A B 1)
      (directPhysicalRankCap hd a₀ (Ja x) (Ja y) U V 1))
    (hClassB:Lnd (positivePostcritical d b₀)ᶜ
      (Jb∘directPhysicalRankCap hd b x' y' A B 1)
      (directPhysicalRankCap hd b₀ (Jb x') (Jb y') U' V' 1)):
    Lnd (finitePostcritical d b₀ M)ᶜ
      ((Jb∘Q∘Ja.symm)∘directPhysicalRankCap hd a₀ (Ja x) (Ja y) U V 1)
      (directPhysicalRankCap hd b₀ (Jb x') (Jb y') U' V' 1):=by
  let G:=Jb∘Q∘Ja.symm
  let C:=directPhysicalRankCap hd a x y A B 1
  let C':=directPhysicalRankCap hd b x' y' A B 1
  let S:=directPhysicalRankCap hd a₀ (Ja x) (Ja y) U V 1
  let S':=directPhysicalRankCap hd b₀ (Jb x') (Jb y') U' V' 1
  have hG:MapsTo G (finitePostcritical d a₀ M)ᶜ (finitePostcritical d b₀ M)ᶜ:=
    actual_paired_model_selected_only_punctures Ja Jb Q (fun k _=>hMa k) (fun k _=>hMb k) hQ
  have hGc:Continuous G:=Jb.continuous.comp (Q.continuous.comp Ja.symm.continuous)
  let P:=selectedReturnPostcritical d a n M
  let P':=selectedReturnPostcritical d b n M
  have hMap:MapsTo Q Pᶜ P'ᶜ:=actual_homeo_maps_complement_of_image Q
    (actual_original_selected_return_marks_image Q hQ)
  have hJb:MapsTo Jb P'ᶜ (finitePostcritical d b₀ M)ᶜ:=
    actual_homeo_maps_complement_of_image Jb (actual_selected_return_marks_image Jb (fun k _=>hMb k))
  have hSub:P⊆positivePostcritical d a:=selectedReturnPostcritical_subset_positive hn a
  have hSub':P'⊆positivePostcritical d b:=selectedReturnPostcritical_subset_positive hn b
  have hPhysical:Lnd P'ᶜ (Q∘C) C':=
    actual_paired_direct_physical_rank_cap_class hd ha.1 hb.1 one_pos one_pos hA hB hA' hB'
      (hSub.trans (actual_positive_postcritical_in_filled hd ha.1))
      (hSub'.trans (actual_positive_postcritical_in_filled hd hb.1))
      (fun he=>hx (hSub he)) (fun he=>hy (hSub he)) (fun he=>hx' (hSub' he)) (fun he=>hy' (hSub' he))
      Q hMap hRayA hRayB hOuter
  have hA₀:Lnd (finitePostcritical d a₀ M)ᶜ (Ja∘C) S:=
    hClassA.mono (compl_subset_compl.2 (finitePostcritical_subset_positive d a₀ M))
  have hB₀:Lnd (finitePostcritical d b₀ M)ᶜ (Jb∘C') S':=
    hClassB.mono (compl_subset_compl.2 (finitePostcritical_subset_positive d b₀ M))
  have h1:Lnd (finitePostcritical d b₀ M)ᶜ (G∘(Ja∘C)) (G∘S):=hA₀.comp hGc hG
  have h2:Lnd (finitePostcritical d b₀ M)ᶜ (Jb∘(Q∘C)) (Jb∘C'):=hPhysical.comp Jb.continuous hJb
  have h1':Lnd (finitePostcritical d b₀ M)ᶜ (Jb∘(Q∘C)) (G∘S):=
    h1.congr (by intro t ht;simp[G,Function.comp_def]) (fun _ _=>rfl)
  exact h1'.symm.trans (h2.trans hB₀)

end GeneralMultibrot.ActualNormalizedFilledEnd
