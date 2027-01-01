/-  Actual finite B10 block selected once per physical descendant.
Both the bounded path-class proof and the endpoints are independent
of the terminal native access rotation. The same projected
concatenation is used for all those accesses. -/
module
public import GeneralMultibrot.ActualB13SharedMetricExitNativePin
public import GeneralMultibrot.ActualB13CommonNativeMetricConcatenation
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualPhaseABoundedMetricTower
open GeneralMultibrot.ActualPhaseAB10 GeneralMultibrot.ActualPhaseANestedRefinement
open GeneralMultibrot.CanonicalDeckStrip GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualB10BoundedPathClass
namespace GeneralMultibrot.ActualNormalizedFilledEnd
local notation "𝔻"=>ball (0:ℂ) 1
set_option maxHeartbeats 4000000

def actualPhysicalBlockDescendant {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}
    (T:Tower hd c b B)(n l κ:ℕ):Fin (T.p (n+l)):=
  ⟨κ%T.p (n+l),Nat.mod_lt _ (T.p_pos _)⟩

theorem actual_shared_bounded_block_concatenation
    {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B Hphys m H C Hlink C' Cx θ Cref:ℝ}
    {T:Tower hd c b B}{hc:c∈RepellingInfinite d}
    {V:RetainedB8Tower T hc Hphys m H C}{X:RetainedB8Cross V Hlink C' Cx}
    {Emax Kshift:ℝ}{A:ℕ→ℕ→ℝ}
    (R:∀n κ,CommonAngleNativeRankStage X Emax Kshift n (A n κ))(hK:0≤Kshift)
    (Q:∀n i,LocalStrips T n i θ Cref)
    (n l:ℕ)(hl:0<l)
    (h:ℕ→ℝ)(hh:∀t,h t∈Ioo 0 θ)
    (τ:Fin (T.p (n+l))→ℕ→ℝ→ℂ)(O:Fin (T.p (n+l))→Set ℂ){Lb:ℝ}
    (hτ:∀v t,t<l→
      let U:=actualNativeDeparture R hK (v.val%T.p (n+t+1)) (n+t)
      let W:=Q (n+t) (T.residue n l v t)
      let j:=actualChildOrdinal T (n+t) (T.residue n l v (t+1))
      Pth 𝔻 (W.oldLift U.label ((h t:ℂ)*I+U.shift))
        (W.childLift j ((h (t+1):ℂ)*I)) (τ v t)∧Bp (O v) Lb (W.Φ∘τ v t)):
    let Γ:=fun κ:ℕ=>
      let v:=actualPhysicalBlockDescendant T n l κ
      concatenate (ordinaryPx (T.φ n (T.residue n l v 0)) ((h 0:ℂ)*I))
        (fun t=>(Q (n+t) (T.residue n l v t)).Φ∘τ v t) l
    (∀κ,
      let v:=actualPhysicalBlockDescendant T n l κ
      Pth (O v) (ordinaryPx (T.φ n (T.residue n l v 0)) ((h 0:ℂ)*I))
        (ordinaryPx (T.φ (n+l) v) ((h l:ℂ)*I)) (Γ κ)∧Bp (O v) ((l:ℝ)*Lb) (Γ κ))∧
    ∀κ κ',κ%T.p (n+l)=κ'%T.p (n+l)→Γ κ=Γ κ':=by
  intro Γ
  refine ⟨?_,?_⟩
  · intro κ v
    let j:=fun t=>actualChildOrdinal T (n+t) (T.residue n l v (t+1))
    let u:=fun t=>(actualNativeDeparture R hK (v.val%T.p (n+t+1)) (n+t)).label
    let k:=fun t=>(actualNativeDeparture R hK (v.val%T.p (n+t+1)) (n+t)).shift
    have hj:∀t,T.child (n+t) (T.residue n l v t) (j t)=T.residue n l v (t+1):=
      actual_block_child_fixed_by_physical_terminal T n l v
    have H:=actual_native_metric_concatenation n l v hl Q j u hj h hh k (τ v)
      (fun t ht=>hτ v t ht)
    simpa only[Γ,v,Nat.add_zero,T.residue_last] using H
  · intro κ κ' he
    have hv:actualPhysicalBlockDescendant T n l κ=actualPhysicalBlockDescendant T n l κ':=Fin.ext he
    dsimp[Γ]
    rw[hv]

end GeneralMultibrot.ActualNormalizedFilledEnd
