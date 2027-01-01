/- Correct higher-degree restriction of the ray-pair shortening
pipeline. A phase fixed by the dth power but different from 1
must not be sent across the satellite root by the nonreturn lemma. -/
module
public import GeneralMultibrot.UnboundedActualFrameUndo
public import GeneralMultibrot.UnboundedActualSideDensity
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.UnboundedActualPeriodicAngle GeneralMultibrot.UnboundedActualRayPairEnd
open GeneralMultibrot.UnboundedActualFrameUndo GeneralMultibrot.UnboundedActualPairUndo
open GeneralMultibrot.UnboundedActualSideDensity GeneralMultibrot.CenterPhaseDynamics
open GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.UnboundedCenterIntegerIndex
open GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.UnboundedActualPartialArmShift GeneralMultibrot.UnboundedActualPairPartialReturn
namespace GeneralMultibrot.UnboundedNonfixedPairs
set_option maxHeartbeats 2000000

def NF (d:ℕ)(α:ℝ):Prop:=(phaseAngle α)^d≠phaseAngle α

/-- Periodic orbits of the degree power cannot acquire a fixed
phase after a finite number of forward iterates. -/
lemma nonfixed_power {d:ℕ}{z:ℂ}(hz:∃q:ℕ,0<q∧z^(d^q)=z)
    (hNF:z^d≠z)(m:ℕ):(z^(d^m))^d≠z^(d^m):=by
  obtain ⟨q,hq,hP⟩:=hz
  intro h
  have hRet:∀l:ℕ,z^(d^(q*l))=z:=by
    intro l
    induction l with
    |zero=>simp
    |succ l ih=>rw [Nat.mul_succ,pow_add,pow_mul,ih,hP]
  have hFix:∀l:ℕ,(z^(d^m))^(d^l)=z^(d^m):=by
    intro l
    induction l with
    |zero=>simp
    |succ l ih=>rw [pow_succ,pow_mul,ih,h]
  have hle:m≤q*(m+1):=by nlinarith
  have he:z=z^(d^m):=by
    calc z=(z^(d^(q*(m+1)))):=(hRet (m+1)).symm
      _=z^(d^m):=by rw [show q*(m+1)=m+(q*(m+1)-m) by omega,pow_add,pow_mul,hFix]
  exact hNF (by rw [he,h])

lemma nf_of_full_image {d:ℕ}{α β:ℝ}(hPer:∃q:ℕ,0<q∧(phaseAngle α)^(d^q)=phaseAngle α)
    (hNF:NF d α){m:ℕ}{r:ℤ}(hr:(d:ℝ)^m*α=β+r):NF d β:=by
  have hB:phaseAngle β=(phaseAngle α)^(d^m):=by
    rw [←phaseAngle_pow,show ((d^m:ℕ):ℝ)=(d:ℝ)^m by push_cast;rfl,hr,phaseAngle_add_int]
  unfold NF at *
  rw [hB]
  exact nonfixed_power hPer hNF m

lemma nf_of_partial_image {d p j m:ℕ}{α β:ℝ}
    (hPer:∃q:ℕ,0<q∧(phaseAngle α)^(d^q)=phaseAngle α)
    (hNF:NF d α){r:ℤ}(hr:(partialExponent d p j m:ℝ)*α=β+r):NF d β:=by
  rcases partialExponent_eq (d:=d) (p:=p) (j:=j) (m:=m) with he|he
  · apply nf_of_full_image hPer hNF (m:=0) (r:=r)
    simpa [he] using hr
  · apply nf_of_full_image hPer hNF (m:=1) (r:=r)
    simpa [he] using hr

/-- The actual d-adic limit is not a different fixed internal
phase. Accordingly one may discard finitely many periodic
approximants, retaining the exact paired external angles. -/
theorem eventually_nonfixed_dadic_limit {d r:ℕ}(hd:2≤d){w:ℂ}
    (hw:w^(d^r)=1){α:ℝ}{u:ℕ→ℝ}
    (hα:α∈Icc (-(1/2):ℝ) (1/2))(hαW:phaseAngle α=w)
    (hu:Tendsto u atTop (𝓝 α))(hPer:∀n,Per d (u n)):
    ∀ᶠ n in atTop,NF d (u n):=by
  have hCc:Continuous phaseAngle:=by unfold phaseAngle;fun_prop
  have hU:Tendsto (fun n=>phaseAngle (u n)) atTop (𝓝 w):=by rw [←hαW];exact (hCc.tendsto _).comp hu
  by_cases hNF:w^d≠w
  · exact (((hU.pow d).sub hU).eventually_ne (sub_ne_zero.2 hNF)).mono (fun _ h=>sub_ne_zero.1 h)
  · have hFix:w^d=w:=not_ne_iff.1 hNF
    have hR:∀m:ℕ,w^(d^m)=w:=by
      intro m
      induction m with
      |zero=>simp
      |succ m ih=>rw [pow_succ,pow_mul,ih,hFix]
    have hw1:w=1:=(hR r).symm.trans hw
    have hα0:α=0:=by
      obtain ⟨k,hk⟩:=phaseAngle_eq_iff.1 (show phaseAngle α=phaseAngle 0 by rw [hαW,hw1];simp [phaseAngle])
      have hk0:(-1:ℝ)<k:=by linarith [hα.1]
      have hk1:(k:ℝ)<1:=by linarith [hα.2]
      have hlo:(-1:ℤ)<k:=by exact_mod_cast hk0
      have hhi:k<1:=by exact_mod_cast hk1
      have h0:k=0:=by omega
      simpa [h0] using hk
    have hd':0<(d:ℝ)-1:=by
      have h1:(1:ℝ)<d:=by exact_mod_cast (show 1<d by omega)
      exact sub_pos.2 h1
    rw [hα0] at hu
    have hClose:=hu.eventually (Metric.ball_mem_nhds (0:ℝ) (one_div_pos.2 hd'))
    filter_upwards [hClose] with n hn
    intro he
    have he':phaseAngle ((d:ℝ)*u n)=phaseAngle (u n):=by rw [phaseAngle_pow];exact he
    obtain ⟨k,hk⟩:=phaseAngle_eq_iff.1 he'
    rw [Real.dist_eq,sub_zero] at hn
    have hSmall:((d:ℝ)-1) * |u n|<1:=by
      have hh:|u n| * ((d:ℝ)-1)<1:=(lt_div_iff₀ hd').1 hn
      simpa [mul_comm] using hh
    have heq:(k:ℝ)=((d:ℝ)-1)*u n:=by linarith
    have hAbs:|(k:ℝ)|<1:=by rw [heq,abs_mul,abs_of_pos hd'];exact hSmall
    have hk0:(-1:ℝ)<k:=(abs_lt.1 hAbs).1
    have hk1:(k:ℝ)<1:=(abs_lt.1 hAbs).2
    have hki0:(-1:ℤ)<k:=by exact_mod_cast hk0
    have hki1:k<1:=by exact_mod_cast hk1
    have hK:k=0:=by omega
    rw [hK,Int.cast_zero] at heq
    have hu0:u n=0:=(mul_eq_zero.1 heq.symm).resolve_left hd'.ne'
    exact (hPer n).1 (by rw [hu0];simp [phaseAngle])

/-- Complete physical one-sided ray approximants with all
degree-fixed phases excluded. -/
theorem actual_side_nonfixed_density {d p:ℕ}(hd:2≤d){c:ℂ}(hc:IsCenter d c p)
    (G:MarkedPhaseFamily d p c){j:ℕ}(hj:j<p)
    {a b:ℝ}(hab:a<b)(hb1:b<a+1)
    (ha:a∈landingAngles d hd c (G.H j 1))(hb:b∈landingAngles d hd c (G.H j 1))
    (hNo:∀θ∈Ioo a b,θ∉landingAngles d hd c (G.H j 1))
    (hZ:orbitPoint d c 0 j∈connectedComponentIn
      (actualClosedRay hd c a (G.H j 1)∪actualClosedRay hd c b (G.H j 1))ᶜ
      (physicalStrip hd c (1,(a+b)/2)))
    {r:ℕ}{w:ℂ}(hw:w^(d^r)=1){θ:ℝ}(hθ:θ∈landingAngles d hd c (G.H j w))
    (hSide:(phaseAngle θ)^(d^(r*p))=phaseAngle a∨(phaseAngle θ)^(d^(r*p))=phaseAngle b):
    ∃α∈Icc (-(1/2):ℝ) (1/2),phaseAngle α=w∧
      ∃ u v:ℕ→ℝ,Tendsto u atTop (𝓝 α)∧Tendsto v atTop (𝓝 θ)∧
        ∀n,u n∈Ioo (-(1/2):ℝ) (1/2)∧Pair d p hd c G j (u n) (v n)∧NF d (u n):=by
  obtain ⟨α,hα,hW,u,v,hu,hv,hPairs⟩:=actual_side_periodic_density hd hc G hj hab hb1 ha hb hNo hZ hw hθ hSide
  have hPer:∀n,Per d (u n):=fun n=>⟨(hPairs n).2.nonzero,(hPairs n).2.periodic⟩
  obtain ⟨a,ha⟩:=(eventually_nonfixed_dadic_limit hd hw hα hW hu hPer).exists_forall_of_atTop
  refine ⟨α,hα,hW,(fun n=>u (n+a)),(fun n=>v (n+a)),?_,?_,?_⟩
  · exact hu.comp (tendsto_add_atTop_nat a)
  · exact hv.comp (tendsto_add_atTop_nat a)
  · intro n
    exact ⟨(hPairs (n+a)).1,(hPairs (n+a)).2,ha _ (by omega)⟩

end GeneralMultibrot.UnboundedNonfixedPairs
