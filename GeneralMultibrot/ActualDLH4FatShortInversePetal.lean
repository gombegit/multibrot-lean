/- The actual short H4 inverse petal already lies in the
original base bush: Fat.R 0 is a true full inverse component
of targetPetal 1 under exactly one original current period.
The fixed target wave belongs to that same Fat packet. -/
module
public import GeneralMultibrot.ActualDLH4FixedFatTargetWaves
public import GeneralMultibrot.ActualDLH4FatModelFullInverse
@[expose] public section
open Set Function Topology Complex
open GeneralMultibrot GeneralMultibrot.ActualDLContextFatBundle
open GeneralMultibrot.ActualDLRealAttachment GeneralMultibrot.ActualGRLocalReturnShrink
open GeneralMultibrot.PolynomialCovering GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualPhaseAFlowerGrowth (actualFlower)
namespace GeneralMultibrot.ActualALMeasuredSelection
noncomputable section

theorem actual_H4_fat_short_inverse_petal {d p q:ℕ}{hd:2≤d}{c:ℂ}
    {O:MarkedReturnData d p c}{N:MarkedReturnData d (p*q) c}
    (F:OriginalFatStagePacket (hd:=hd) O N)(k:Fin p):
    let Q:=(F.C k).H.symm ''(F.fat k).R 0
    let Q':=targetPetal (F.C k) N 1
    IsCompact Q∧IsConnected Q∧IsPreconnected Qᶜ∧Q.Nontrivial∧
    IsCompact Q'∧IsConnected Q'∧IsPreconnected Q'ᶜ∧Q'.Nontrivial∧
    Q⊆actualFlower N.L k∧Q'⊆actualFlower N.L k∧
    ∃x∈Q,((criticalIter d c)^[p]) x∈Q'∧
      Q=connectedComponentIn (((criticalIter d c)^[p])⁻¹'Q') x∧
      ∃w∈Q',w∉criticalValueSet d c p:=by
  dsimp only
  let C:=F.C k
  let Fat:=F.fat k
  let Q:=C.H.symm ''Fat.R 0
  let Q':=targetPetal C N 1
  obtain ⟨hQc,hQp,hQf,hQn,_⟩:=Fat.physicalP 0
  obtain ⟨hQ'c,hQ'p,hQ'f,hQ'n,_,_⟩:=Fat.physicalQ 1
  have hEq:Q=targetPetal C N 0:=by
    have hImage:C.H ''targetPetal C N 0=(criticalIter d F.a)^[0] ''littleFill F.L.L:=
      (Fat.physicalQ 0).2.2.2.2.2
    rw [iterate_zero,image_id] at hImage
    change C.H.symm ''Fat.R 0=targetPetal C N 0
    rw [Fat.Rzero,←hImage,image_image]
    simp
  have hQB:Q⊆actualFlower N.L k:=hEq.symm ▸ actual_original_target_petal_in_flower F k 0
  have hQ'B:Q'⊆actualFlower N.L k:=actual_original_target_petal_in_flower F k 1
  obtain ⟨x,hx⟩:=hQn.nonempty
  have hComp:Q=connectedComponentIn (((criticalIter d c)^[p])⁻¹'Q') x:=by
    simpa only [Nat.mul_one,Nat.sub_zero] using Fat.physicalComp 0 1 (by omega) x hx
  have hFx:((criticalIter d c)^[p]) x∈Q':=by
    apply @connectedComponentIn_subset ℂ _ (((criticalIter d c)^[p])⁻¹'Q') x x
    rw [←hComp]
    exact hx
  have hFin:(criticalValueSet d c p).Finite:=(finite_Icc 1 p).image _
  obtain ⟨w,hw,hReg⟩:=(hQ'p.isPreconnected.infinite_of_nontrivial hQ'n).exists_notMem_finite hFin
  exact ⟨hQc,hQp,hQf,hQn,hQ'c,hQ'p,hQ'f,hQ'n,hQB,hQ'B,x,hx,hFx,hComp,w,hw,hReg⟩

end
end GeneralMultibrot.ActualALMeasuredSelection
