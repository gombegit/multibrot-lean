/- Exact finite literal orbit in the true old slit after the verified
period-congruence restriction. Both integer turn and exponent reduction
are handled explicitly. -/
module
public import GeneralMultibrot.UnboundedActualSlowPortraitRays
public import GeneralMultibrot.UnboundedSiblingShortestPair
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.UnboundedActualSiblingWordOrbit
open UnboundedActualSlowPortraitRays UnboundedSiblingAnglesGeneral
open ActualDynamicalRayOrder ActualCoLandingPeriod UnbrokenPeriodicProfile
set_option maxHeartbeats 1200000

theorem phase_eq_of_lifts {a b α β:ℝ}(hWidth:β<α+1)(ha:a∈Ioo α β)(hb:b∈Ioo α β)
    (hEq:phaseAngle a=phaseAngle b):a=b:=by
  obtain ⟨m,hm⟩:=phaseAngle_eq_iff.1 hEq
  have hM1:(m:ℝ)<1:=by linarith [ha.2,hb.1]
  have hM0:(-1:ℝ) < m:=by linarith [ha.1,hb.2]
  have h1 : m < 1 :=by exact_mod_cast hM1
  have h0 : -1 < m :=by exact_mod_cast hM0
  have he:m=0:=by omega
  simpa [he] using hm

theorem shifted_base_literal_in_slit {d p q:ℕ}(hd:2≤d)(hp:0<p)(hq:2≤q)
    (A B:ℤ){α β θ:ℝ}(hWidth:β<α+1)(hθ:θ∈Ioo α β)
    (hWords:∀ j∈Icc (1:ℕ) q,gam d p A B q j∈Ioo α β)
    {i:ℕ}(hi:p∣i)(hPhase:phaseAngle θ=(phaseAngle (gam d p A B q q))^(d^i)):
    ∃ j∈Icc (1:ℕ) q,θ=gam d p A B q j:=by
  obtain ⟨m,hm⟩:=hi
  let u:=phaseAngle (gam d p A B q q)
  let R:=fun z:ℂ=>z^(d^p)
  have hP:IsPeriodicPt R q u:=by
    change (fun z:ℂ=>z^(d^p))^[q] u=u
    rw [iterate_phase_power,←pow_mul]
    exact gam_phase_period hd hp (by omega) A B q
  have hE:phaseAngle θ=R^[m] u:=by
    rw [hPhase,hm]
    simp only [R,u,iterate_phase_power,←pow_mul]
  let m₀:=m%q
  have hm₀:m₀<q:=Nat.mod_lt _ (by omega)
  have hMod:R^[m₀] u=R^[m] u:=hP.iterate_mod_apply m
  let j:=q-m₀
  have hj:j∈Icc (1:ℕ) q:=⟨by dsimp [j];omega,by dsimp [j];omega⟩
  obtain ⟨l,hl⟩:=gam_double hd hp A B q j
  have he:q-j=m₀:=by dsimp [j];omega
  have hG:phaseAngle (gam d p A B q j)=R^[m₀] u:=by
    simp only [R,u,iterate_phase_power,←pow_mul]
    rw [←phaseAngle_pow,show ((d^(p*m₀):ℕ):ℝ)=(d:ℝ)^(p*m₀) by push_cast;rfl,←he,hl,phaseAngle_add_int]
  exact ⟨j,hj,phase_eq_of_lifts hWidth hθ (hWords j hj) (hE.trans (hMod.symm.trans hG.symm))⟩

theorem normalized_pair_same_turn {a b α β A B δ:ℝ}
    (hHalf:β-α≤1/2)(ha:a∈Ioo α β)(hb:b∈Ioo α β)
    (hA:phaseAngle a=phaseAngle A)(hB:phaseAngle b=phaseAngle B)
    (hGap:0<B-A)(hBound:B-A≤δ)(hδ:δ<1/2):
    a<b∧B-A=b-a∧∃ m:ℤ,A=a+m∧B=b+m:=by
  obtain ⟨m,hm⟩:=phaseAngle_eq_iff.1 hA.symm
  obtain ⟨n,hn⟩:=phaseAngle_eq_iff.1 hB.symm
  have hDiff:(n:ℝ)-m=B-A-(b-a):=by linarith
  have hRange0:-1<((n-m:ℤ):ℝ):=by push_cast;linarith [ha.1,ha.2,hb.1,hb.2]
  have hRange1:((n-m:ℤ):ℝ)<1:=by push_cast;linarith [ha.1,ha.2,hb.1,hb.2]
  have h0 : -1 < n-m :=by exact_mod_cast hRange0
  have h1 : n-m < 1 :=by exact_mod_cast hRange1
  have he:n=m:=by omega
  rw [he] at hn
  exact ⟨by linarith,by linarith,m,hm,hn⟩

end GeneralMultibrot.UnboundedActualSiblingWordOrbit
