/-  Confirm that a common physical metric exit is compatible
with EVERY requested next native access. The oldLift label and
integer of the next departure come from the selected genuine
G; they never enter the preceding τ endpoint. -/
module
public import GeneralMultibrot.ActualB13SharedPhysicalBlockMetricChoice
public import GeneralMultibrot.ActualB13RetainedCrossOrdinaryShift
@[expose] public section
noncomputable section
open GeneralMultibrot.CanonicalQuadCore (S)
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualPhaseABoundedMetricTower
open GeneralMultibrot.ActualPhaseAB10 GeneralMultibrot.ActualPhaseANestedRefinement
open GeneralMultibrot.CanonicalDeckStrip GeneralMultibrot.RepellingLandingMotion
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 4500000

theorem actual_shared_metric_exit_native_pin
    {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B Hphys m H C Hlink C' Cx θ Cref:ℝ}
    {T:Tower hd c b B}{hc:c∈RepellingInfinite d}
    {V:RetainedB8Tower T hc Hphys m H C}{X:RetainedB8Cross V Hlink C' Cx}
    {Emax Kshift:ℝ}{A:ℕ→ℕ→ℝ}
    (R:∀n κ,CommonAngleNativeRankStage X Emax Kshift n (A n κ))(hK:0≤Kshift)
    (Q:∀n i,LocalStrips T n i θ Cref)(F:∀n i,Fin (T.q n)→ℂ→ℂ)
    (hChild:∀n i j,(Q n i).childLift j=((V.W n i).g j).T'∘F n i j)
    (hFm:∀n i j,MapsTo (F n i j) (S θ) (S ((V.W n i).childH j)))
    (hFp:∀n i j,∀z∈S θ,F n i j (z+1)=F n i j z+1)
    (hOld:∀n i j u,(Q (n+1) (T.child n i j)).oldLift u=
      X.cross.G n i j u∘(Q n i).childLift j)
    (n κ:ℕ):
    let v:Fin (T.p (n+1)):=⟨κ%T.p (n+1),Nat.mod_lt _ (T.p_pos _)⟩
    let i:=actualChildParent T n v
    let j:=actualChildOrdinal T n v
    let D:=(R n κ).step i j
    let U:=actualNativeDeparture R hK κ (n+1)
    ∀z∈S θ,D.G ((Q n i).childLift j z)=(Q (n+1) v).oldLift U.label (z+U.shift):=by
  intro v i j D U z hz
  have h:=actual_retained_cross_germ_is_ordinary_oldLift_shift X Q F hChild hFm hFp hOld
    n i j ((R n κ).label i j) D.shift D.native z hz
  have he:T.child n i j=v:=actualChildParentOrdinal T n v
  rw[he] at h
  exact h

/-- Actual physical descendants and all access rotations at a
block's terminal bush have identical earlier address words. 
At internal fine steps the current next access is the residue
of the terminal physical phase; only the LAST target native
access carries the final absolute rotation. -/
def actualBlockNextAccess {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}
    (T:Tower hd c b B)(n l κ t:ℕ):ℕ:=
  if t+1=l then κ else κ%T.p (n+t+2)

theorem actualBlockNextAccess_physical_child
    {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}
    (T:Tower hd c b B)(n l κ t:ℕ)(ht:t<l):
    actualBlockNextAccess T n l κ t%T.p (n+t+1)=κ%T.p (n+t+1):=by
  by_cases h:t+1=l
  · simp[actualBlockNextAccess,h]
  · rw[actualBlockNextAccess,if_neg h]
    exact Nat.mod_mod_of_dvd _ (show T.p (n+t+1)∣T.p (n+t+2) from dvd_mul_right _ _)

theorem actualBlockNextAccess_internal
    {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}
    (T:Tower hd c b B)(n l κ t:ℕ)(ht:t+1<l):
    actualBlockNextAccess T n l κ t=
      (κ%T.p (n+l))%T.p (n+(t+1)+1):=by
  have hD:T.p (n+t+2)∣T.p (n+l):=by
    have H:=tower_period_dvd T (n+t+2) (l-(t+2))
    simpa only[show n+t+2+(l-(t+2))=n+l by omega] using H
  rw[actualBlockNextAccess,if_neg (Nat.ne_of_lt ht)]
  simpa only[Nat.add_assoc,Nat.reduceAdd] using (Nat.mod_mod_of_dvd κ hD).symm

end GeneralMultibrot.ActualNormalizedFilledEnd
