/- Source-only. One common-angle native rank family is fixed
before choosing any metric piece. The old access label at level t
is the actual target of the previous retained native map, while the
child label is the genuine descendant residue. The prescribed
metric estimates hold after this independent old-lift relabeling. -/
module
public import GeneralMultibrot.ActualB13CommonAngleNativeRankFamily
public import GeneralMultibrot.ActualB13LocalStripsIndependentNativeLabel
public import GeneralMultibrot.ActualB13NativeResidueMetricOldLabels
public import GeneralMultibrot.ActualB13PrescribedPieceShiftedStart
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualPhaseABoundedMetricTower
open GeneralMultibrot.ActualPhaseAB10 GeneralMultibrot.ActualPhaseANestedRefinement
open GeneralMultibrot.CanonicalDeckStrip GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualB13LandedPathClass GeneralMultibrot.ActualB10BoundedPathClass
namespace GeneralMultibrot.ActualNormalizedFilledEnd
local notation "𝔻"=>ball (0:ℂ) 1
set_option maxHeartbeats 6000000

def commonNativeResidueOldLabel
    {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B Hphys m H C Hlink C' Cx:ℝ}
    {T:Tower hd c b B}{hc:c∈RepellingInfinite d}
    {V:RetainedB8Tower T hc Hphys m H C}{X:RetainedB8Cross V Hlink C' Cx}
    {Emax Kshift:ℝ}{A:ℕ→ℝ}(S:∀n,CommonAngleNativeRankStage X Emax Kshift n (A n))
    (n l:ℕ)(v:Fin (T.p (n+l)))(j:∀t,Fin (T.q (n+t)))(u₀:Fin (T.q n)):
    ∀t,Fin (T.q (n+t))
  | 0=>u₀
  | t+1=>(S (n+t)).label (T.residue n l v t) (j t)

theorem actual_common_native_prescribed_metric_piece
    {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B Hphys m H C Hlink C' Cx δ R₀ γ θ Cref Ls:ℝ}
    {T:Tower hd c b B}{hc:c∈RepellingInfinite d}
    {V:RetainedB8Tower T hc Hphys m H C}{X:RetainedB8Cross V Hlink C' Cx}
    {Emax Kshift:ℝ}{A:ℕ→ℝ}(S:∀n,CommonAngleNativeRankStage X Emax Kshift n (A n))
    (hKshift:0≤Kshift)
    (M:Metrics T δ R₀ γ)(hB:0<B)(hδ:0<δ)(hR₀:1<R₀)(hγ:0<γ)
    (hθ:0<θ)(hLs0:0≤Ls)(hLs:∀x:ℝ,‖deriv Real.smoothTransition x‖≤Ls)
    (Q:∀n i,LocalStrips T n i θ Cref):
    ∃y₁:ℝ,0<y₁∧∀ya yO yI ye:ℝ,0<ya→ya<yO→0<yI→yI<ye→yO≤y₁→ye≤y₁→
      ∃lmin:ℕ,0<lmin∧∀l≥lmin,∃h:ℕ→ℝ,∃Lb:ℝ,0≤Lb∧
        (∀t,h t∈Ioo 0 θ)∧h 0=ya∧h l=ye∧
        ∀n (v:Fin (T.p (n+l)))(u₀:Fin (T.q n)) (O:Set ℂ),
          descendantPiece T n l v (heightRadius yO) (heightRadius yI)⊆O→
        ∃j:∀t,Fin (T.q (n+t)),
          (∀t,T.child (n+t) (T.residue n l v t) (j t)=T.residue n l v (t+1))∧
          let u:=commonNativeResidueOldLabel S n l v j u₀
          let D:=fun t=>(S (n+t)).step (T.residue n l v t) (j t)
          let k:ℕ→ℤ:=fun | 0=>0 | t+1=>(D t).shift
          let W:=fun t=>Q (n+t) (T.residue n l v t)
          let a:=fun t=>(W t).oldLift (u t) ((h t:ℂ)*I+k t)
          let b:=fun t=>(W t).childLift (j t) ((h (t+1):ℂ)*I)
          ∃τ:ℕ→ℝ→ℂ,∀t<l,Pth 𝔻 (a t) (b t) (τ t)∧Bp O Lb ((W t).Φ∘τ t):=by
  obtain ⟨y₁,hy₁,hP⟩:=actual_tower_prescribed_piece_bridges_shifted_start T M hB hc hδ hR₀ hγ hθ hKshift hLs0 hLs (Cref:=Cref)
  refine ⟨y₁,hy₁,?_⟩
  intro ya yO yI ye ha0 haO hi0 hie hO1 he1
  obtain ⟨lmin,hlmin,hL⟩:=hP ya yO yI ye ha0 haO hi0 hie hO1 he1
  refine ⟨lmin,hlmin,?_⟩
  intro l hl
  obtain ⟨h,Lb,hLb,hHeight,h0,hEnd,hStep⟩:=hL l hl
  refine ⟨h,Lb,hLb,hHeight,h0,hEnd,?_⟩
  intro n v u₀ O hO
  choose j hj using fun t:ℕ=>T.residue_child n l v t
  refine ⟨j,hj,?_⟩
  intro u D k W a b
  have hk:∀t,|(k t:ℝ)|≤Kshift:=by
    intro t
    cases t with
    | zero=>simpa[k] using hKshift
    | succ t=>exact (D t).shiftBd
  have hEx:∀t:ℕ,∃τ:ℝ→ℂ,t<l→Pth 𝔻 (a t) (b t) τ∧Bp O Lb ((W t).Φ∘τ):=by
    intro t
    by_cases ht:t<l
    · let W':=relabelNativeOldLift (W t) (fun _=>u t)
      obtain ⟨τ,hτ,hBp⟩:=hStep n v t ht W' (j t) (hj t) O hO (k t) (hk t)
      exact ⟨τ,fun _=>⟨hτ,hBp⟩⟩
    · exact ⟨fun _=>0,fun h=>False.elim (ht h)⟩
  choose τ hτ using hEx
  exact ⟨τ,hτ⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
