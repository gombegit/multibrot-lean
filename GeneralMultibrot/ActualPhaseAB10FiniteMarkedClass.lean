/- The entire finite physical piece path is in the relative
postcritical homotopy class of the very same chosen B8 normalized
disk segments, with literal phase indices. This allows the B8
access class compatibility to be inserted without a new winding
choice. -/
module
public import GeneralMultibrot.ActualPhaseAB10PostcriticalClass
public import GeneralMultibrot.ActualB10PathHomotopyClass
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualPhaseABoundedMetricTower
open GeneralMultibrot.ActualCircleEnergySeparation GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualB10BoundedPathClass GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.UnboundedDiskMetric
open GeneralMultibrot.UnboundedNoWinding (cat_zero cat_one)
namespace GeneralMultibrot.ActualPhaseAB10
set_option maxHeartbeats 3200000
local notation "𝔻"=>ball (0:ℂ) 1

theorem actual_finite_piece_same_marked_segment_class {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B δ R γ:ℝ}
    (T:Tower hd c b B)(M:Metrics T δ R γ)(hc:c∈RepellingInfinite d)
    {θ C y:ℝ}(hy:0<y)(hyθ:y<θ){n l:ℕ}(hl:0<l)(a:Fin (T.p (n+l)))
    (W:∀m:ℕ,LocalStrips T (n+m) (T.residue n l a m) θ C)
    (j:∀m:ℕ,Fin (T.q (n+m)))
    (hj:∀m,T.child (n+m) (T.residue n l a m) (j m)=T.residue n l a (m+1))
    (g:ℕ→ℝ→ℂ)
    (hg:∀m<l,Pth 𝔻 ((W m).oldLift (j m) ((y:ℂ)*I))
      ((W m).childLift (j m) ((y:ℂ)*I)) (g m)):
    let za:=fun m=>ordinaryPx (T.φ (n+m) (T.residue n l a m)) ((y:ℂ)*I)
    let u:=fun m=>(W m).oldLift (j m) ((y:ℂ)*I)
    let v:=fun m=>(W m).childLift (j m) ((y:ℂ)*I)
    SameClass (postcritical d c)ᶜ
      (concatenate (za 0) (fun m=>(W m).Φ∘g m) l)
      (concatenate (za 0) (fun m=>(W m).Φ∘fun t:ℝ=>u m+(t:ℂ)*(v m-u m)) l):=by
  intro za u v
  have hyS:((y:ℂ)*I)∈S θ:=by simp[S,hy,hyθ]
  have hProjD(m:ℕ):DifferentiableOn ℂ (W m).Φ 𝔻:=
    ((W m).A.Qdiff.comp (W m).D.φd (W m).D.φb.mapsTo).comp (W m).cover.diff
      (fun z hz=>((W m).cover.maps hz).1)
  have hAvoid(m:ℕ):MapsTo (W m).Φ 𝔻 (postcritical d c)ᶜ:=(W m).Φ_avoid_postcritical M hc
  have hBase:za 0∈(postcritical d c)ᶜ:=by
    have H:=(W 0).oldProject (j 0) _ hyS
    have he:(W 0).Φ ((W 0).oldLift (j 0) ((y:ℂ)*I))=za 0:=H
    exact he ▸ hAvoid 0 ((W 0).oldMaps (j 0) hyS)
  have hS(m:ℕ)(hm:m<l):SameClass (postcritical d c)ᶜ
      ((W m).Φ∘g m) ((W m).Φ∘fun t:ℝ=>u m+(t:ℂ)*(v m-u m)):=
    actual_disk_segment_same_class (hProjD m).continuousOn (hAvoid m) (hg m hm)
  have hSt(m:ℕ)(hm:m<l):(W m).Φ (g m 0)=za m:=by
    rw[(hg m hm).2.2.1]
    exact (W m).oldProject (j m) _ hyS
  have hEn(m:ℕ)(hm:m<l):(W m).Φ (g m 1)=za (m+1):=by
    rw[(hg m hm).2.2.2]
    have H:=(W m).childProject (j m) _ hyS
    rwa[hj m] at H
  have hEnd(m:ℕ)(hm:m≤l):concatenate (za 0) (fun m=>(W m).Φ∘g m) m 1=za m:=by
    cases m with
    | zero=>rfl
    | succ m=>exact cat_one.trans (hEn m (by omega))
  have H:∀m≤l,SameClass (postcritical d c)ᶜ
      (concatenate (za 0) (fun m=>(W m).Φ∘g m) m)
      (concatenate (za 0) (fun m=>(W m).Φ∘fun t:ℝ=>u m+(t:ℂ)*(v m-u m)) m):=by
    intro m
    induction m with
    | zero=>intro _;exact SameClass.refl continuousOn_const (fun _ _=>hBase)
    | succ m ih=>
      intro hm
      exact (ih (by omega)).cat (hS m (by omega)) ((hEnd m (by omega)).trans (hSt m (by omega)).symm)
  exact H l le_rfl

end GeneralMultibrot.ActualPhaseAB10
