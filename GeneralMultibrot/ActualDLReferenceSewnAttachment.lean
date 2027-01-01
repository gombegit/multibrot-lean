/- Actual H4 reference attachment in the sewn surface. Both
reference paths from the same model beta-side physical component
land in ONE true clipped old-bush region. Its complete compact
contact data are transported by the genuine embedded cap chart;
no global inverse for the physical projection Q is invoked. -/
module
public import GeneralMultibrot.ActualDLReferenceHybridAttachment
public import GeneralMultibrot.ActualDLHomeomorphicAttachment
public import GeneralMultibrot.ActualFilledEndDataCore
@[expose] public section
open Set Function Topology Complex Bornology unitInterval
open GeneralMultibrot
open GeneralMultibrot.ActualDLMaximalPruning GeneralMultibrot.ActualDLHomeomorphicAttachment
open GeneralMultibrot.ActualFilledEndData
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 1500000

theorem actual_H4_sewn_reference_attachment {d:ℕ}{hd:2≤d}{a:ℂ}(ha:a∈multibrotSet d)
    (R:RaySector hd a)(H:ℂ≃ₜℂ){J T K W Y L:Set ℂ}(hHJ:H ''J=filledJuliaSet d a)
    (hT:IsCompact T)(hTc:IsPreconnected T)(hTJ:T⊆J)(hK:IsCompact K)(hKT:K⊆T)
    (hW:IsOpen W)(hWb:IsBounded W)(hWf:IsPreconnected Wᶜ)(hTW:T⊆W)
    (A:FilledEnd Y L)(hWV:W⊆A.V)
    (hDis:Disjoint (H ''K) R.reg)
    {v α:ℂ}(hv:v∈T\K)(hvR:H v∈R.reg)(hx:H.symm R.x∈K)
    (Γ:Path (H.symm R.x) α)(Λ:Path v α)
    (hΓ:∀t:I,0<t→Γ t∈(H.symm ''R.reg)∩W)(hΛ:∀t:I,Λ t∈(H.symm ''R.reg)∩W):
    ∃B:PhysicalAttachment (A.H ''T) (A.H ''K) (A.D\(A.H ''K)),
      B.p=A.H (H.symm R.x)∧A.H v∈B.B∩((A.H ''T)\(A.H ''K))∧
      (∀t:I,0<t→A.H (Γ t)∈B.B)∧(∀t:I,A.H (Λ t)∈B.B)∧
      (∀t:I,0<t→A.Q (A.H (Γ t))=Γ t)∧(∀t:I,A.Q (A.H (Λ t))=Λ t):=by
  obtain ⟨B,hB,hBp,hvB⟩:=actual_H4_hybrid_model_attachment ha R H hHJ hT hTc hTJ hK hKT hW hWb hWf hTW hx hDis hv hvR
  obtain ⟨hΓB,hΛB⟩:=actual_H4_inside_paths_same_clipped_attachment B hB hBp Γ Λ hΓ hΛ
  obtain ⟨D,hD,hDp⟩:=actual_homeomorphic_attachment B A.H
  have hSub:A.H ''(W\K)⊆A.D\(A.H ''K):=by
    rintro _ ⟨z,hz,rfl⟩
    refine ⟨A.HV (mem_image_of_mem _ (hWV hz.1)),?_⟩
    rintro ⟨w,hw,he⟩
    exact hz.2 (A.H.injective he ▸ hw)
  let D':PhysicalAttachment (A.H ''T) (A.H ''K) (A.D\(A.H ''K)):=
    ⟨D.B,D.p,D.openB,D.simplyB,D.boundedB,D.m.trans hSub,D.contact,D.approach,D.unique,D.preconnectedApproach,D.components⟩
  refine ⟨D',by change D.p=_;rw [hDp,hBp],?_,?_,?_,?_,?_⟩
  · refine ⟨?_,mem_image_of_mem A.H hv.1,?_⟩
    · change A.H v∈D.B
      rw [hD]
      exact mem_image_of_mem _ hvB
    · rintro ⟨w,hw,he⟩
      exact hv.2 (A.H.injective he ▸ hw)
  · intro t ht
    change A.H (Γ t)∈D.B
    rw [hD]
    exact mem_image_of_mem _ (hΓB t ht)
  · intro t
    change A.H (Λ t)∈D.B
    rw [hD]
    exact mem_image_of_mem _ (hΛB t)
  · intro t ht;exact A.QH (hWV (hΓ t ht).2)
  · intro t;exact A.QH (hWV (hΛ t).2)

end GeneralMultibrot.ActualDLRealAttachment
