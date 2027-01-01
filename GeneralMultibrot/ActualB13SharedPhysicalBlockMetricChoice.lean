/-  The prescribed B10 metric chain is chosen by its genuine
terminal PHYSICAL bush, not by the next native access label.
The shift and label at every departure belong to that
departure's current ancestor access; the terminal target shift
is not a parameter of any metric path in the block. -/
module
public import GeneralMultibrot.ActualB13AllAccessCanonicalRotation
public import GeneralMultibrot.ActualB13CommonNativePrescribedMetricPiece
public import GeneralMultibrot.ActualB13SharedLowRouteWClass
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualPhaseABoundedMetricTower
open GeneralMultibrot.ActualPhaseAB10 GeneralMultibrot.ActualPhaseANestedRefinement
open GeneralMultibrot.CanonicalDeckStrip GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualB13LandedPathClass GeneralMultibrot.ActualB10BoundedPathClass
namespace GeneralMultibrot.ActualNormalizedFilledEnd
local notation "𝔻"=>ball (0:ℂ) 1
set_option maxHeartbeats 7000000

structure ActualNativeDeparture {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}
    (T:Tower hd c b B)(Kshift:ℝ)(n:ℕ) where
  label:Fin (T.q n)
  shift:ℤ
  bound:|(shift:ℝ)|≤Kshift

/-- At positive levels, the actual prior native step for
the FULL current access determines its departure. Root
oldLift is independent of label, and root shift is zero. -/
def actualNativeDeparture
    {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B Hphys m H C Hlink C' Cx:ℝ}
    {T:Tower hd c b B}{hc:c∈RepellingInfinite d}
    {V:RetainedB8Tower T hc Hphys m H C}{X:RetainedB8Cross V Hlink C' Cx}
    {Emax Kshift:ℝ}{A:ℕ→ℕ→ℝ}
    (R:∀n κ,CommonAngleNativeRankStage X Emax Kshift n (A n κ))
    (hK:0≤Kshift)(κ:ℕ):(n:ℕ)→ActualNativeDeparture T Kshift n
  | 0=>⟨⟨0,by have:2≤T.q 0:=(T.qBound 0).1;omega⟩,0,by simpa using hK⟩
  | n+1=>
    let v:Fin (T.p (n+1)):=⟨κ%T.p (n+1),Nat.mod_lt _ (T.p_pos _)⟩
    let i:=actualChildParent T n v
    let j:=actualChildOrdinal T n v
    let D:=(R n κ).step i j
    ⟨(R n κ).label i j,D.shift,D.shiftBd⟩

theorem actual_block_access_from_same_physical_terminal
    {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}(T:Tower hd c b B)
    (n l κ κ' t:ℕ)(ht:t<l)
    (hκ:κ%T.p (n+l)=κ'%T.p (n+l)):
    κ%T.p (n+t+1)=κ'%T.p (n+t+1):=by
  have hD:T.p (n+t+1)∣T.p (n+l):=by
    have H:=tower_period_dvd T (n+t+1) (l-(t+1))
    have he:n+t+1+(l-(t+1))=n+l:=by omega
    simpa only[he] using H
  rw[←Nat.mod_mod_of_dvd κ hD,←Nat.mod_mod_of_dvd κ' hD,hκ]

theorem actual_block_child_fixed_by_physical_terminal
    {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}(T:Tower hd c b B)
    (n l:ℕ)(v:Fin (T.p (n+l)))(t:ℕ):
    T.child (n+t) (T.residue n l v t)
      (actualChildOrdinal T (n+t) (T.residue n l v (t+1)))=T.residue n l v (t+1):=by
  have hP:actualChildParent T (n+t) (T.residue n l v (t+1))=T.residue n l v t:=by
    apply Fin.ext
    change (v.val%T.p (n+(t+1)))%T.p (n+t)=v.val%T.p (n+t)
    exact Nat.mod_mod_of_dvd _ (dvd_mul_right _ _)
  rw[←hP]
  exact actualChildParentOrdinal _ _ _

theorem actual_choose_shared_physical_block_metric_paths
    {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B Hphys m H C Hlink C' Cx δ R₀ γ θ Cref Ls:ℝ}
    {T:Tower hd c b B}{hc:c∈RepellingInfinite d}
    {V:RetainedB8Tower T hc Hphys m H C}{X:RetainedB8Cross V Hlink C' Cx}
    {Emax Kshift:ℝ}{A:ℕ→ℕ→ℝ}
    (R:∀n κ,CommonAngleNativeRankStage X Emax Kshift n (A n κ))
    (hK:0≤Kshift)
    (M:Metrics T δ R₀ γ)(hB:0<B)(hδ:0<δ)(hR₀:1<R₀)(hγ:0<γ)
    (hθ:0<θ)(hLs0:0≤Ls)(hLs:∀x:ℝ,‖deriv Real.smoothTransition x‖≤Ls)
    (Q:∀n i,LocalStrips T n i θ Cref):
    ∃y₁:ℝ,0<y₁∧∀ya yO yI ye:ℝ,0<ya→ya<yO→0<yI→yI<ye→yO≤y₁→ye≤y₁→
      ∃lmin:ℕ,0<lmin∧∀l≥lmin,∃h:ℕ→ℝ,∃Lb:ℝ,0≤Lb∧
        (∀t,h t∈Ioo 0 θ)∧h 0=ya∧h l=ye∧
        ∀(O:∀n:ℕ,Fin (T.p (n+l))→Set ℂ),
          (∀n v,descendantPiece T n l v (heightRadius yO) (heightRadius yI)⊆O n v)→
        ∃τ:∀n:ℕ,Fin (T.p (n+l))→ℕ→ℝ→ℂ,
          ∀n v t,t<l→
            let U:=actualNativeDeparture R hK (v.val%T.p (n+t+1)) (n+t)
            let W:=Q (n+t) (T.residue n l v t)
            let j:=actualChildOrdinal T (n+t) (T.residue n l v (t+1))
            Pth 𝔻 (W.oldLift U.label ((h t:ℂ)*I+U.shift))
              (W.childLift j ((h (t+1):ℂ)*I)) (τ n v t)∧
              Bp (O n v) Lb (W.Φ∘τ n v t):=by
  classical
  obtain ⟨y₁,hy₁,hP⟩:=actual_tower_prescribed_piece_bridges_shifted_start T M hB hc hδ hR₀ hγ hθ hK hLs0 hLs (Cref:=Cref)
  refine ⟨y₁,hy₁,?_⟩
  intro ya yO yI ye ha0 haO hi0 hie hO1 he1
  obtain ⟨lmin,hlmin,hL⟩:=hP ya yO yI ye ha0 haO hi0 hie hO1 he1
  refine ⟨lmin,hlmin,?_⟩
  intro l hl
  obtain ⟨h,Lb,hLb,hHeight,h0,hEnd,hStep⟩:=hL l hl
  refine ⟨h,Lb,hLb,hHeight,h0,hEnd,?_⟩
  intro O hO
  have hEx:∀n v t,∃τ:ℝ→ℂ,t<l→
      let U:=actualNativeDeparture R hK (v.val%T.p (n+t+1)) (n+t)
      let W:=Q (n+t) (T.residue n l v t)
      let j:=actualChildOrdinal T (n+t) (T.residue n l v (t+1))
      Pth 𝔻 (W.oldLift U.label ((h t:ℂ)*I+U.shift))
        (W.childLift j ((h (t+1):ℂ)*I)) τ∧Bp (O n v) Lb (W.Φ∘τ):=by
    intro n v t
    by_cases ht:t<l
    · let U:=actualNativeDeparture R hK (v.val%T.p (n+t+1)) (n+t)
      let W:=Q (n+t) (T.residue n l v t)
      let W':=relabelNativeOldLift W (fun _=>U.label)
      let j:=actualChildOrdinal T (n+t) (T.residue n l v (t+1))
      obtain ⟨τ,hτ,hBp⟩:=hStep n v t ht W' j (actual_block_child_fixed_by_physical_terminal T n l v t)
        (O n v) (hO n v) U.shift U.bound
      exact ⟨τ,fun _=>⟨hτ,hBp⟩⟩
    · exact ⟨fun _=>0,fun h=>False.elim (ht h)⟩
  choose τ hτ using hEx
  exact ⟨τ,hτ⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
