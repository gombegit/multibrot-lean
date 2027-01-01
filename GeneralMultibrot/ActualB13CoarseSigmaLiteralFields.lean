/- The literal total coarse σ is defined from the same physical
terminal g,g′ array used by the retained-native last proof.
Its valid residues have the exact physical path and uniform Bp
provided by the prescribed B10 terminal producer. -/
module
public import GeneralMultibrot.ActualB13LiteralCoarseLastPathAssembly
public import GeneralMultibrot.ActualB13CoarseMetricsFromPhysicalData
@[expose] public section
noncomputable section
open Set Function Topology Metric Complex
open GeneralMultibrot GeneralMultibrot.ActualPhaseABoundedMetricTower
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualPhaseAB10
open GeneralMultibrot.ActualB13LandedPathClass GeneralMultibrot.ActualB10BoundedPathClass
open GeneralMultibrot.ActualNormalizedFilledEnd
namespace GeneralMultibrot.ActualNormalizedFilledEnd

def actualLiteralCoarseSigma
    {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B θ Cref:ℝ}
    (T:Tower hd c b B)(Q:∀n i,LocalStrips T n i θ Cref)
    (l:ℕ)(g g':ℕ→ℕ→ℝ→ℂ)(j k:ℕ):ℝ→ℂ:=
  let κ:=actualTowerIndex T (l*j+1) k
  let i:=actualChildParent T (l*j) κ
  join ((Q (l*j) i).Φ∘g j k) (g' j k)

theorem actual_literal_coarse_sigma_fields
    {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B θ Cref:ℝ}
    (T:Tower hd c b B)(Q:∀n i,LocalStrips T n i θ Cref)
    (l:ℕ)(χ:∀n,Fin (T.p n)→ℂ≃ₜℂ)
    {r Λ c₁ Lb C:ℝ}(hC:Lb≤C)
    (g g':ℕ→ℕ→ℝ→ℂ)
    (hPath:∀j k,(hk:k<T.p (l*j+1))→
      let κ:Fin (T.p (l*j+1)):=⟨k,hk⟩
      let i:=actualChildParent T (l*j) κ
      let W:=Q (l*j) i
      let x:=actualSideMark d c k
      let ρ:=actualCoarseρ T c₁ l j k
      let O:=actualSideChartLastPiece d c T.p l (actualCoarseχ T χ l) (actualCoarseρ T c₁ l) r Λ j i.val
      FullPath O ((actualCoarseχ T χ l j i.val).symm (1/(Λ:ℂ)))
        (x+(ρ:ℂ)) (join (W.Φ∘g j k) (g' j k))∧Bp O Lb (join (W.Φ∘g j k) (g' j k))):
    ∀j k,k<T.p (l*j+1)→
      let i:=k%T.p (l*j)
      let O:=actualSideChartLastPiece d c T.p l (actualCoarseχ T χ l) (actualCoarseρ T c₁ l) r Λ j i
      FullPath O ((actualCoarseχ T χ l j i).symm (1/(Λ:ℂ)))
        (actualSideMark d c k+(actualCoarseρ T c₁ l j k:ℂ)) (actualLiteralCoarseSigma T Q l g g' j k)∧
      Bp O C (actualLiteralCoarseSigma T Q l g g' j k):=by
  intro j k hk i O
  have he:actualTowerIndex T (l*j+1) k=(⟨k,hk⟩:Fin (T.p (l*j+1))):=Fin.ext (Nat.mod_eq_of_lt hk)
  obtain ⟨hP,hB⟩:=hPath j k hk
  unfold actualLiteralCoarseSigma
  rw [he]
  exact ⟨hP,hB.1,hB.2.1,fun p hp u hu => (hB.2.2 p hp u hu).trans hC⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
