/-  All inputs of the coarse rank-block homotopy are here selected
from one actual R/Q fine block. The metric fine path remains the
chosen physical terminal-indexed path. Each G and β belongs to the
actual full next access (including the final rotation). The disk
start pin uses the retained corrected deck, not merely projection. -/
module
public import GeneralMultibrot.ActualB13CoarseRimRadialCompletion
public import GeneralMultibrot.ActualB13CommonStageLiteralBridges
public import GeneralMultibrot.ActualB13FullOrbitAvoidance
@[expose] public section
noncomputable section
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal (add_mem)
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualPhaseABoundedMetricTower
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualPhaseAB10
open GeneralMultibrot.ActualB13LandedPathClass GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.CanonicalDeckStrip
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 6000000
local notation "𝔻"=>ball (0:ℂ) 1
local notation "I₁"=>Icc (0:ℝ) 1

theorem actual_retained_b8_projection_continuous_and_base
    {d:ℕ}{hd:2≤d}{c:ℂ}{bound:ℕ}{B Hphys m H C:ℝ}
    {T:Tower hd c bound B}{hc:c∈RepellingInfinite d}
    (V:RetainedB8Tower T hc Hphys m H C)(n:ℕ)(i:Fin (T.p n)):
    ContinuousOn (V.W n i).Φ 𝔻∧(V.W n i).Φ 0=phaseDivider T n i:=by
  let W:=V.W n i
  have hCov:GeneralMultibrot.CanonicalHyperbolic.Univ W.Ω W.p:=
    ⟨W.cover.diff,W.cover.maps,W.cover.deriv_ne,W.cover.lift⟩
  obtain ⟨hPd,_⟩:=actual_filled_projection_regular W.A W.D hCov sdiff_subset
  let x:=phaseDivider T n i
  have hx:x∈T.K n i:=(GeneralMultibrot.ActualPhaseAFlowerGrowth.actual_state_next_flowers hd (T.qBound n).1 hc (T.yPeriod n)
    (show (0:ℝ)<1 by norm_num) (T.L n) (T.L (n+1)) (T.G n) (T.G (n+1))
    (T.cell n) (T.cell (n+1)) (T.nest n) i).2.2.1
  refine ⟨hPd.continuousOn,?_⟩
  change W.A.Q (W.D.φ (W.p 0))=x
  rw[show W.p 0=W.D.ψ (W.A.H x) from (V.full n i).data.hp0,
    W.D.left _ (W.A.HV (mem_image_of_mem _ (W.A.KV hx)))]
  exact W.A.QH (W.A.KV hx)

def actualNativeBlockTail (a:ℂ)(t:ℝ):ℂ:=(1-t:ℝ)•a

lemma actual_native_block_tail_full {a:ℂ}(ha:a∈𝔻):
    FullPath 𝔻 a 0 (actualNativeBlockTail a):=by
  refine ⟨by unfold actualNativeBlockTail;fun_prop,?_,by simp[actualNativeBlockTail],by simp[actualNativeBlockTail]⟩
  intro t ht
  have h:‖a‖<1:=mem_ball_zero_iff.1 ha
  rw[mem_ball_zero_iff,actualNativeBlockTail,norm_smul,Real.norm_of_nonneg (sub_nonneg.2 ht.2)]
  exact (mul_le_mul_of_nonneg_right (show 1-t≤1 by linarith[ht.1]) (norm_nonneg a)).trans_lt (by simpa using h)

theorem actual_fine_block_native_data
    {d:ℕ}{hd:2≤d}{c:ℂ}{bound:ℕ}{B Hphys m H C Hlink C' Cx θ Cref:ℝ}
    {T:Tower hd c bound B}{hc:c∈RepellingInfinite d}
    {V:RetainedB8Tower T hc Hphys m H C}{X:RetainedB8Cross V Hlink C' Cx}
    {Emax Kshift:ℝ}{A:ℕ→ℕ→ℝ}
    (R:∀n κ,CommonAngleNativeRankStage X Emax Kshift n (A n κ))(hK:0≤Kshift)
    (Q:∀n i,LocalStrips T n i θ Cref)(F:∀n i,Fin (T.q n)→ℂ→ℂ)
    (hΦ:∀n i,(Q n i).Φ=(V.W n i).Φ)
    (hChild:∀n i j,(Q n i).childLift j=((V.W n i).g j).T'∘F n i j)
    (hFm:∀n i j,MapsTo (F n i j) (S θ) (S ((V.W n i).childH j)))
    (hFp:∀n i j,∀z∈S θ,F n i j (z+1)=F n i j z+1)
    (hOld:∀n i j u,(Q (n+1) (T.child n i j)).oldLift u=X.cross.G n i j u∘(Q n i).childLift j)
    (n l κ:ℕ)(h:ℕ→ℝ)(hh:∀t,h t∈Ioo 0 θ)
    (g:Fin (T.p (n+l))→ℕ→ℝ→ℂ)
    (hg:∀v t,t<l→
        let U:=actualNativeDeparture R hK (v.val%T.p (n+t+1)) (n+t)
        let W:=Q (n+t) (T.residue n l v t)
        let j:=actualChildOrdinal T (n+t) (T.residue n l v (t+1))
        FullPath 𝔻 (W.oldLift U.label ((h t:ℂ)*I+U.shift))
          (W.childLift j ((h (t+1):ℂ)*I)) (g v t)):
    let v:=actualPhysicalBlockDescendant T n l κ
    let k:=actualFineBlockAccess T n l κ
    let i:=fun t=>T.residue n l v t
    let j:=fun t=>actualChildOrdinal T (n+t) (i (t+1))
    let U:=fun t=>actualNativeDeparture R hK (k t) (n+t)
    let D:=fun t=>(R (n+t) (k (t+1))).step (i t) (j t)
    let Φ:=fun t=>(Q (n+t) (i t)).Φ
    let G:=fun t=>(D t).G
    let a:=fun t=>(Q (n+t) (i t)).oldLift (U t).label ((h t:ℂ)*I+(U t).shift)
    let b:=fun t=>(Q (n+t) (i t)).childLift (j t) ((h (t+1):ℂ)*I)
    let q:=fun t=>(D t).path
    let r:=fun t=>actualNativeBlockTail (a t)
    let β:=fun t=>actualCommonStageBridgePath (R (n+t) (k (t+1)))
      ⟨k (t+1)%T.p (n+t+1),Nat.mod_lt _ (T.p_pos _)⟩
    (∀t≤l,ContinuousOn (Φ t) 𝔻∧MapsTo (Φ t) 𝔻 (positivePostcritical d c)ᶜ∧
      Φ t 0=phaseDivider T (n+t) (i t)∧FullPath 𝔻 (a t) 0 (r t))∧
    ∀t<l,ContinuousOn (G t) 𝔻∧MapsTo (G t) 𝔻 𝔻∧
      (∀z∈𝔻,Φ (t+1) (G t z)=Φ t z)∧
      FullPath 𝔻 (a t) (b t) (g v t)∧G t (b t)=a (t+1)∧
      FullPath 𝔻 (G t 0) 0 (q t)∧EqOn (Φ (t+1)∘q t) (β t) I₁:=by
  intro v k i j U D Φ G a b q r β
  have hChildExact(t:ℕ):T.child (n+t) (i t) (j t)=i (t+1):=
    actual_block_child_fixed_by_physical_terminal T n l v t
  have hPC(t:ℕ):actualChildParent T (n+t) (i (t+1))=i t:=by
    apply Fin.ext
    change (v.val%T.p (n+(t+1)))%T.p (n+t)=v.val%T.p (n+t)
    exact Nat.mod_mod_of_dvd _ (dvd_mul_right _ _)
  have hS(t:ℕ):((h t:ℂ)*I)∈S θ:=by simpa [S] using hh t
  have hShift(t:ℕ):((h t:ℂ)*I+(U t).shift)∈S θ:=by
    exact add_mem (hS t) (U t).shift
  refine ⟨?_,?_⟩
  · intro t ht
    have hP:=actual_retained_b8_projection_continuous_and_base V (n+t) (i t)
    refine ⟨?_,?_,?_,actual_native_block_tail_full ((Q (n+t) (i t)).oldMaps (U t).label (hShift t))⟩
    · simpa only[Φ,hΦ] using hP.1
    · simpa only[Φ,hΦ] using actual_B8_projection_avoids_full_positive_orbit hc (V.W (n+t) (i t))
    · simpa only[Φ,hΦ] using hP.2
  · intro t ht
    have hNext:k (t+1)%T.p (n+t+1)=(i (t+1)).val:=by
      simpa only[Nat.add_assoc] using actual_fine_block_physical_vertex T n l κ (t+1) (by omega)
    have hV:(⟨k (t+1)%T.p (n+t+1),Nat.mod_lt _ (T.p_pos _)⟩:Fin (T.p (n+t+1)))=i (t+1):=
      Fin.ext hNext
    have hDep:k t=v.val%T.p (n+t+1):=actual_fine_block_departure_residue T n l κ t ht
    refine ⟨(D t).Gd.continuousOn,(D t).Gm,?_,?_,?_,(D t).pathDisk,?_⟩
    · intro z hz
      have H:=(D t).Gphys z hz
      rw [hChildExact] at H
      simpa only[Φ,hΦ] using! H
    · have H:=hg v t ht
      simpa only[a,b,U,hDep] using H
    · have H:=actual_shared_metric_exit_native_pin R hK Q F hChild hFm hFp hOld (n+t) (k (t+1))
        ((h (t+1):ℂ)*I) (hS (t+1))
      rw [hV,hPC] at H
      exact H
    · have H:=(actual_common_stage_literal_bridge (R (n+t) (k (t+1))) (i t) (j t)).2
      rw [hChildExact] at H
      dsimp only [β, actualCommonStageBridgePath, Φ]
      rw [hNext,hΦ]
      exact H

end GeneralMultibrot.ActualNormalizedFilledEnd
