/- The actual fine block paths and last paths are made in the
literal coarse Side pieces, with strict physical annulus margins. -/
module
public import GeneralMultibrot.ActualB13SharedBoundedBlockConcatenation
public import GeneralMultibrot.ActualB13PhysicalChartPieceMargins
public import GeneralMultibrot.ActualB13AllAccessLastMetricPathsOuterMargin
public import GeneralMultibrot.ActualB14GeneralSideInterface
@[expose] public section
noncomputable section
open Set Metric Topology Complex Function
open GeneralMultibrot GeneralMultibrot.ActualPhaseABoundedMetricTower
open GeneralMultibrot.ActualPhaseAB10 GeneralMultibrot.ActualPhaseANestedRefinement
open GeneralMultibrot.CanonicalDeckStrip GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualCircleEnergySeparation GeneralMultibrot.ActualPrimitiveRoundHost
open GeneralMultibrot.ActualB13LandedPathClass GeneralMultibrot.ActualB10BoundedPathClass
namespace GeneralMultibrot.ActualNormalizedFilledEnd
local notation "𝔻"=>ball (0:ℂ) 1
local notation "I₁"=>Icc (0:ℝ) 1
set_option maxHeartbeats 7000000

def actualTowerIndex {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}
    (T:Tower hd c b B)(n k:ℕ):Fin (T.p n):=⟨k%T.p n,Nat.mod_lt _ (T.p_pos _)⟩

def actualCoarseχ {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}
    (T:Tower hd c b B)(χ:∀n,Fin (T.p n)→ℂ≃ₜℂ)(l j i:ℕ):ℂ≃ₜℂ:=
  χ (l*j) (actualTowerIndex T (l*j) i)

def actualCoarseρ {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}
    (T:Tower hd c b B)(c₁:ℝ)(l j k:ℕ):ℝ:=
  c₁*Metric.diam (T.K (l*j+1) (actualTowerIndex T (l*j+1) k))

theorem actual_TowerIndex_val {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}
    (T:Tower hd c b B)(n:ℕ)(i:Fin (T.p n)):
    actualTowerIndex T n i.val=i:=Fin.ext (Nat.mod_eq_of_lt i.isLt)

theorem actual_ordinary_metric_rim_point
    {K:Set ℂ}{φ θ:ℂ→ℂ}(E:ExteriorPair K φ θ)
    (χ:ℂ≃ₜℂ){Rχ r₀ h:ℝ}(hR:0<Rχ)(hh:0<h)
    (h₀:r₀≤heightRadius h)
    (hχ:∀z∉K,r₀≤‖θ z‖→χ z=θ z/(Rχ:ℂ)):
    χ.symm (heightRadius h/(Rχ:ℂ))=ordinaryPx φ ((h:ℂ)*I):=by
  apply χ.injective
  rw[χ.apply_symm_apply]
  have hW:(heightRadius h:ℂ)∈ExteriorWinding.exterior:=by
    change 1<‖(Real.exp (2*Real.pi*h):ℂ)‖
    rw[norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.one_lt_exp_iff.2 (by positivity)
  have he:ordinaryPx φ ((h:ℂ)*I)=φ (heightRadius h:ℂ):=by
    rw[ordinaryPx,heightRadius]
    congr 1
    rw[show -2*(Real.pi:ℂ)*I*((h:ℂ)*I)=(2*Real.pi*h:ℝ) by push_cast;linear_combination -2*(Real.pi:ℂ)*(h:ℂ)*Complex.I_mul_I,
      ←Complex.ofReal_exp]
  rw[he,hχ _ (E.phi_maps hW) (by rw[E.left _ hW,norm_real,heightRadius,Real.norm_of_nonneg (Real.exp_pos _).le];exact h₀),
    E.left _ hW]

theorem actual_coarse_middle_piece_contains_descendant
    {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}(T:Tower hd c b B)
    (χ:∀n,Fin (T.p n)→ℂ≃ₜℂ)(l j:ℕ)(v:Fin (T.p (l*j+l)))
    {r Λ Rχ rO rI:ℝ}(hΛ:0<Λ)(hr:0<r)
    (hO:rO≤Rχ*(r/Λ))(hI:Rχ*(1/r)<rI)
    (hParent:∀n i,{z:ℂ|‖χ n i z‖<r/Λ}=ActualCircleEnergySeparation.roundInside (T.K n i) (T.θ n i) (Rχ*(r/Λ)))
    (hChild:∀n i,{z:ℂ|‖χ n i z‖≤1/r}=ActualPrimitiveRoundHost.closedOrdinaryDisk (T.K n i) (T.θ n i) (Rχ*(1/r))):
    descendantPiece T (l*j) l v rO rI⊆
      actualSideChartChildPiece T.p l (actualCoarseχ T χ l) r Λ j (v.val%T.p (l*j)):=by
  have H:=actual_descendant_piece_sub_literal_χ_piece T χ (l*j) l v hΛ hr hO hI
    (hParent _ _) (hChild _)
  intro z hz
  obtain ⟨h1,h2⟩:=H hz
  have he:l*(j+1)=l*j+l:=Nat.mul_succ l j
  refine ⟨?_,?_⟩
  · simpa only[actualCoarseχ,actualTowerIndex,Tower.residue,Nat.add_zero,Nat.mod_mod] using! h1
  · intro i hi hpar
    let w:Fin (T.p (l*j+l)):=⟨i,he ▸ hi⟩
    have hw:T.residue (l*j) l w 0=T.residue (l*j) l v 0:=Fin.ext hpar
    have h:=h2 w hw
    unfold actualCoarseχ
    rw [he, show actualTowerIndex T (l*j+l) i = w from Fin.ext (Nat.mod_eq_of_lt w.isLt)]
    exact h

theorem actual_coarse_last_piece_contains_physical
    {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}(T:Tower hd c b B)
    (χ:∀n,Fin (T.p n)→ℂ≃ₜℂ)(l j:ℕ)(i:Fin (T.p (l*j)))
    {r Λ Rχ rO c₁:ℝ}(hΛ:0<Λ)(hr:0<r)
    (hO:rO≤Rχ*(r/Λ))
    (hParent:∀n i,{z:ℂ|‖χ n i z‖<r/Λ}=ActualCircleEnergySeparation.roundInside (T.K n i) (T.θ n i) (Rχ*(r/Λ))):
    sidePiece T (l*j) i rO c₁ r⊆
      actualSideChartLastPiece d c T.p l (actualCoarseχ T χ l) (actualCoarseρ T c₁ l) r Λ j i.val:=by
  have H:=actual_side_piece_sub_literal_χ_last T χ (l*j) i (c₁:=c₁) hΛ hr hO (hParent _ _)
  intro z hz
  obtain ⟨h1,h2⟩:=H hz
  refine ⟨?_,?_⟩
  · simpa only[actualCoarseχ,actual_TowerIndex_val] using h1
  · intro k hk hpar
    let v:Fin (T.p (l*j+1)):=⟨k,hk⟩
    let a:=actualChildOrdinal T (l*j) v
    have hp:actualChildParent T (l*j) v=i:=Fin.ext hpar
    have hc:T.child (l*j) i a=v:=by rw[←hp];exact actualChildParentOrdinal _ _ _
    have h:=h2 a
    rw[hc] at h
    simpa only[actualCoarseρ,actualTowerIndex,Nat.mod_eq_of_lt hk,orbitMark,actualSideMark,v] using! h

end GeneralMultibrot.ActualNormalizedFilledEnd
