/- Same original Fat context's entire parent little-fill phase,
and hence the beta-side closed window, lies in the selected
earlier inflated physical cap. The parent residue is determined
by the given nonempty base flower and disjoint earlier flowers;
the entire-phase containment is already supplied by the actual
earlier prefix reservoir construction (not inferred from Ephys). -/
module
public import GeneralMultibrot.ActualDLOriginalPrunedTargetPacket
public import GeneralMultibrot.ActualDLSelectedLagEarlierContext
@[expose] public section
open Set Function Topology Complex
open GeneralMultibrot
open GeneralMultibrot.ActualALMeasuredSelection GeneralMultibrot.ActualDLPhysicalMarkContext
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualDLMaximalPruning
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualGRLocalReturnShrink
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment

theorem actual_H4_original_window_in_earlier_cap {d n u q:ℕ}{hd:2≤d}{c:ℂ}
    (hn:0<n)(hu:0<u)
    {O:MarkedReturnData d (n*u) c}{N:MarkedReturnData d ((n*u)*q) c}
    (F:OriginalFatStagePacket (hd:=hd) O N)(k:Fin (n*u))(i:Fin n)
    (hSub:littleFill N.L⊆littleFill O.L)
    (hParent:actualFlower N.L k⊆actualFlower O.L i)
    (hDis:Pairwise (fun i j:Fin n=>Disjoint (actualFlower O.L i) (actualFlower O.L j)))
    (hBase:(actualFlower N.L k).Nonempty)
    {Y K:Set ℂ}(A:FilledEnd Y K)(hPrev:actualFlower O.L i⊆K):
    (F.C k).K⊆K∧(F.C k).K⊆A.V∧
      (F.C k).H.symm ''(closure ((F.fat k).V 1).reg∩filledJuliaSet d F.a)⊆A.V:=by
  let r:Fin n:=⟨k.val%n,Nat.mod_lt _ hn⟩
  have hPh:=actual_original_stage_parent_residue (hd:=hd) hn hu O N hSub k
  have hr:actualFlower N.L k⊆actualFlower O.L r:=hPh.2.trans hPh.1
  obtain ⟨z,hz⟩:=hBase
  have hRI:r=i:=by
    by_contra he
    exact disjoint_left.1 (hDis he) (hr hz) (hParent hz)
  have hK:(F.C k).K⊆K:=by
    rw [F.material]
    exact hPh.1.trans (show actualFlower O.L r⊆K by rw[hRI];exact hPrev)
  have hV:(F.C k).K⊆A.V:=hK.trans A.KV
  have hWin:(F.C k).H.symm ''(closure ((F.fat k).V 1).reg∩filledJuliaSet d F.a)⊆(F.C k).K:=by
    rintro w ⟨v,hv,rfl⟩
    obtain ⟨z,hz,he⟩:=((F.C k).Himg.symm ▸ hv.2 : v∈(F.C k).H ''(F.C k).K)
    rw [←he,(F.C k).H.symm_apply_apply];exact hz
  exact ⟨hK,hV,hWin.trans hV⟩

end GeneralMultibrot.ActualDLRealAttachment
