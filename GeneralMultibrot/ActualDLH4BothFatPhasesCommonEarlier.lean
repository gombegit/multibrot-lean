/- The two actual newest-star incident Fat phases share the
SAME earlier original flower, because both whole phase
materials contain the identical true physical old divider.
This supports simultaneous reference neighborhoods in the
same selected earlier cap, not an independently chosen cap. -/
module
public import GeneralMultibrot.ActualDLH4OriginalWindowInEarlierCap
public import GeneralMultibrot.ActualDLH4SelectedAbsoluteFatRoots
@[expose] public section
open Set Function Topology Complex
open GeneralMultibrot GeneralMultibrot.ActualDLRealAttachment
open GeneralMultibrot.ActualGRLocalReturnShrink GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualDLPhysicalMarkContext
open GeneralMultibrot.ActualDLContextFatBundle
noncomputable section
open GeneralMultibrot.ActualPhaseAFlowerGrowth (actualFlower)
namespace GeneralMultibrot.ActualALMeasuredSelection

theorem actual_H4_both_fat_phases_common_earlier
    {d n u q:ℕ}{hd:2≤d}{c:ℂ}(hn:0<n)(hu:0<u)
    {O:MarkedReturnData d (n*u) c}{N:MarkedReturnData d ((n*u)*q) c}
    (F:OriginalFatStagePacket (hd:=hd) O N)(k₀ k₁:Fin (n*u))(i:Fin n)
    (hSub:littleFill N.L⊆littleFill O.L)
    (hParent:actualFlower N.L k₀⊆actualFlower O.L i)
    (hDis:Pairwise (fun i j:Fin n=>Disjoint (actualFlower O.L i) (actualFlower O.L j)))
    (hBase:(actualFlower N.L k₀).Nonempty)
    (hRoot:(F.C k₀).H.symm F.β=(F.C k₁).H.symm F.β)
    {Y K:Set ℂ}(A:FilledEnd Y K)(hPrev:actualFlower O.L i⊆K):
    (F.C k₀).K⊆K∧(F.C k₁).K⊆K∧
      (F.C k₀).K⊆A.V∧(F.C k₁).K⊆A.V:=by
  let r₀:Fin n:=⟨k₀.val%n,Nat.mod_lt _ hn⟩
  let r₁:Fin n:=⟨k₁.val%n,Nat.mod_lt _ hn⟩
  have hβ:F.β∈filledJuliaSet d F.a:=periodicPoint_bounded_orbit ⟨one_pos,F.βfix⟩
  have hRootK(k:Fin (n*u)):(F.C k).H.symm F.β∈(F.C k).K:=by
    obtain ⟨z,hz,he⟩:=((F.C k).Himg.symm ▸ hβ:F.β∈(F.C k).H ''(F.C k).K)
    rwa [←he,(F.C k).H.symm_apply_apply]
  have hP₀:(F.C k₀).K⊆actualFlower O.L r₀:=by
    rw [F.material]
    exact (actual_original_stage_parent_residue (hd:=hd) hn hu O N hSub k₀).1
  have hP₁:(F.C k₁).K⊆actualFlower O.L r₁:=by
    rw [F.material]
    exact (actual_original_stage_parent_residue (hd:=hd) hn hu O N hSub k₁).1
  have hR:r₀=r₁:=by
    by_contra h
    exact disjoint_left.1 (hDis h) (hP₀ (hRootK k₀)) (hRoot.symm ▸ hP₁ (hRootK k₁))
  have hC₀:actualFlower N.L k₀⊆actualFlower O.L r₀:=
    (actual_original_stage_parent_residue (hd:=hd) hn hu O N hSub k₀).2.trans
      (actual_original_stage_parent_residue (hd:=hd) hn hu O N hSub k₀).1
  obtain ⟨w,hw⟩:=hBase
  have hRi:r₀=i:=by
    by_contra h
    exact disjoint_left.1 (hDis h) (hC₀ hw) (hParent hw)
  have hK₀:(F.C k₀).K⊆K:=hP₀.trans (hRi.symm ▸ hPrev)
  have hK₁:(F.C k₁).K⊆K:=hP₁.trans ((hR.symm.trans hRi).symm ▸ hPrev)
  exact ⟨hK₀,hK₁,hK₀.trans A.KV,hK₁.trans A.KV⟩

end GeneralMultibrot.ActualALMeasuredSelection
