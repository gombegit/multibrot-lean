/- Use the entire genuine old Jordan host as source filled chart
with identity physical projection. The chosen next-level filled
normalization then has an actual holomorphic section on this
whole host, with exact cap identity and no replacement sector
or artificial globally injective physical projection. -/
module
public import GeneralMultibrot.ActualFilledInclusionConstruction
public import GeneralMultibrot.ActualPhaseAFullAccessAxesCycle
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalStripAutomorphism
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.ActualFilledInclusionConstruction
open GeneralMultibrot.ActualOldStarCells GeneralMultibrot.ActualPhaseANestedRefinement
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualPhaseARelativeAttachment
open GeneralMultibrot.ActualPhaseAFlowerAnnulus GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualPhaseAGlobalStarWidths GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.LittleCycleDynamics GeneralMultibrot.UnboundedEquipotentialRiemann
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 3000000

theorem actual_filled_host_section {Y K Ω:Set ℂ}(B:FilledEnd Y K)
    (hΩ:IsOpen Ω)(hΩs:IsSimplyConnected Ω)(hΩb:IsBounded Ω)
    (hK:IsCompact K)(hKc:IsPreconnected K)(hKf:IsPreconnected Kᶜ)(hKn:K.Nontrivial)
    (hKΩ:K⊆Ω)(hFree:Ω\K⊆Y)(hYK:Y⊆Kᶜ)(hYb:IsBounded Y)
    {b:ℂ}(D:DiskCoordinates B.D b):
    ∃g:ℂ→ℂ,DifferentiableOn ℂ g Ω∧InjOn g Ω∧MapsTo g Ω (ball 0 1)∧
      (∀z∈Ω,B.Q (D.φ (g z))=z)∧
      MapsTo g (Ω\K) (ball (0:ℂ) 1\D.ψ '' B.C)∧
      ∃W:Set ℂ,IsOpen W∧K⊆W∧W⊆Ω∧W⊆B.V∧
        ∀z∈W,g z=D.ψ (B.H z):=by
  let H:ℂ≃ₜℂ:=Homeomorph.refl ℂ
  have hHC:H '' K=K:=by simp[H]
  have hHD:H '' Ω⊆Ω:=by simp[H]
  have hHd:DifferentiableOn ℂ H Ω:=by change DifferentiableOn ℂ id Ω;exact differentiableOn_id
  have hId:EqOn (id ∘ H) id Ω:=by intro z hz;rfl
  have hReg:∀z∈Ω,deriv (id:ℂ→ℂ) z≠0:=by intro z hz;simp
  obtain ⟨G,Gd,Gm,GC,Ge,Gn,W,hWo,hWK,hWΩ,hWV,hW⟩:=
    actual_filled_inclusion_constructed (D:=Ω) (C:=K) (V:=Ω) (Q:=id)
      hΩ B.Dopen hΩs hΩb hK hKc hKf hKn hKΩ hHC B.HC hKΩ B.KV
      hΩ hΩb B.Vjordan.isOpen hHD B.HV hHd B.Hdiff differentiableOn_id B.Qdiff
      hReg hId B.QH (fun z hz=>hFree hz) hYK hYb B.ext B.U B.Jdiff B.Jbij B.Jproj B.low
  let g:=D.ψ ∘ G
  have hgd:DifferentiableOn ℂ g Ω:=D.ψd.comp Gd Gm
  have hgm:MapsTo g Ω (ball 0 1):=D.ψb.mapsTo.comp Gm
  have hge:∀z∈Ω,B.Q (D.φ (g z))=z:=by
    intro z hz
    change B.Q (D.φ (D.ψ (G z)))=z
    rw[D.left _ (Gm hz)]
    exact Ge _ hz
  have hgi:InjOn g Ω:=fun z hz w hw he=>(hge z hz).symm.trans ((congrArg (B.Q ∘ D.φ) he).trans (hge w hw))
  have hOut:MapsTo g (Ω\K) (ball (0:ℂ) 1\D.ψ '' B.C):=by
    intro z hz
    refine ⟨hgm hz.1,?_⟩
    rintro ⟨v,hv,he⟩
    have H:v=G z:=D.ψb.injOn (B.CD hv) (Gm hz.1) he
    have hk:B.Q (G z)∈K:=B.Qcap.mapsTo (H ▸ hv)
    have he':B.Q (G z)=z:=Ge z hz.1
    rw[he'] at hk
    exact hz.2 hk
  refine ⟨g,hgd,hgi,hgm,hge,hOut,W,hWo,hWK,hWΩ,hWV,?_⟩
  intro z hz
  change D.ψ (G z)=D.ψ (B.H z)
  rw[show G z=G (H z) by rfl,hW _ hz]

end GeneralMultibrot.ActualNormalizedFilledEnd
