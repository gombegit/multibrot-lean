/- Finite atlas Taylor observations use the same physical polynomial
return in all charts. Each chart controls all finitely many derivatives
on its own small disk by Cauchy. No common sample points or analyticity
at unrelated zeros of the physical scale are required. -/
module
public import GeneralMultibrot.ActualPrimitiveActualReturnJetParameter
public import GeneralMultibrot.ActualPrimitiveActualJetChartPhysicalDomain
public import GeneralMultibrot.ActualPrimitiveCommonObservationWeights
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Polynomial
open scoped Classical BigOperators
open GeneralMultibrot
open GeneralMultibrot.ActualPrimitiveCopyCorridorJetFits
open GeneralMultibrot.ActualPrimitiveActualReturnJetParameter
open GeneralMultibrot.ActualPrimitiveActualJetChartPhysicalDomain
open GeneralMultibrot.ActualPrimitiveCommonObservationWeights
open GeneralMultibrot.ActualPrimitiveChartFrontierFiniteSamples
open GeneralMultibrot.ActualPrimitiveCenterRadius
namespace GeneralMultibrot.ActualPrimitivePhysicalJetObservationWeights
set_option maxHeartbeats 4000000

variable {d:ℕ}{hd:2≤d}{I:Type*}[Fintype I][DecidableEq I]

def JetIndex (X:I→JetChart d hd):=Σ i:I,Fin ((X i).jetCount+1)
instance (X:I→JetChart d hd):Fintype (JetIndex X):=by unfold JetIndex;infer_instance

def jetObservation (X:I→JetChart d hd)(n:ℕ)(σ:ℂ)(j:JetIndex X)(c:ℂ):ℂ:=
    (jetScale (X j.1):ℂ)*iteratedDeriv j.2.val (actualReturn d n σ c) 0

def jetTarget (X:I→JetChart d hd)(j:JetIndex X):ℂ:=
    (jetScale (X j.1):ℂ)*iteratedDeriv j.2.val (X j.1).G 0

theorem actual_weighted_error_eq_jet (X:I→JetChart d hd)(n:ℕ)(σ:ℂ)(i:I)(c:ℂ):
    error (fun j:JetIndex X=>j.1) (jetObservation X n σ) (jetTarget X) i c=
       jetError (X i) (actualReturn d n σ c):=by
  unfold error jetObservation jetTarget jetError
  unfold JetIndex
  rw[Fintype.sum_sigma]
  simp_rw[←mul_sub]
  simp

theorem actual_jet_observation_analytic (X:I→JetChart d hd)(n:ℕ)(σ:ℂ)
    (j:JetIndex X){V:Set ℂ}(hV:∀c∈V,(scalePolynomial d n σ).eval c≠0):
    AnalyticOnNhd ℂ (jetObservation X n σ j) V:=by
  intro c hc
  exact analyticAt_const.mul (actual_return_jet_parameter_analytic d n j.2.val σ c (hV c hc))

theorem actual_uniform_jet_observation_weight_bounds (X:I→JetChart d hd)
    {b:ℝ}(hb:0<b):
    ∃Wlo Whi:ℝ,∀(n:ℕ)(hp:3≤n+1)(σ a:ℂ){L:ℝ}
      (hCap:∀i,(X i).cap/2<L)
      (ha:‖(normalizedCriticalPolynomial d n σ).eval a‖<L)
      (hU:IsOpen (GeneralMultibrot.ActualPrimitiveParameterDomain.domain
        (normalizedCriticalPolynomial d n σ) L a)),
      ∀i c,c∈closure (physicalOO (n:=n) (X i) σ a L)→
        Wlo≤weight (fun j:JetIndex X=>j.1) (jetObservation X n σ) (jetTarget X) b i c∧
        weight (fun j:JetIndex X=>j.1) (jetObservation X n σ) (jetTarget X) b i c≤Whi:=by
  classical
  have hRoom(i:I):∃r>0,closedBall (0:ℂ) r⊆(X i).Up:=by
    have h0:(0:ℂ)∈(X i).Up:=(X i).Wsub (subset_closure ((X i).model.HW (subset_closure (X i).model.zero)))
    obtain ⟨r,hr,hR⟩:=Metric.isOpen_iff.1 (X i).Upopen 0 h0
    exact ⟨r/2,half_pos hr,(closedBall_subset_ball (half_lt_self hr)).trans hR⟩
  choose r hr hR using hRoom
  let M(i:I)(j:JetIndex X):ℝ:=jetScale (X j.1)*
      ((j.2.val.factorial:ℝ)*((X i).cap/2)/(r i)^j.2.val)
  have hM:∀i j,0≤M i j:=by intro i j;have hri:=hr i; have hcap:=(X i).capPos;dsimp[M,jetScale];positivity
  let H:ℝ:=1+∑i:I,∑j:JetIndex X,M i j
  let T:ℝ:=1+∑j:JetIndex X,‖jetTarget X j‖
  have hH:0≤H:=by
    exact add_nonneg zero_le_one (Finset.sum_nonneg fun i _=>Finset.sum_nonneg fun j _=>hM i j)
  have hT:0≤T:=by dsimp[T];positivity
  have hHM(i:I)(j:JetIndex X):M i j≤H:=by
    dsimp[H]
    have h1:M i j≤∑k:JetIndex X,M i k:=Finset.single_le_sum (fun k _=>hM i k) (Finset.mem_univ j)
    have h2:∑k:JetIndex X,M i k≤∑l:I,∑k:JetIndex X,M l k:=
      Finset.single_le_sum (fun l _=>Finset.sum_nonneg fun k _=>hM l k) (Finset.mem_univ i)
    linarith
  have hTarget(j:JetIndex X):‖jetTarget X j‖≤T:=by
    dsimp[T]
    linarith[Finset.single_le_sum (fun j (_:j∈(Finset.univ:Finset (JetIndex X)))=>norm_nonneg (jetTarget X j)) (Finset.mem_univ j)]
  refine ⟨-b*(Fintype.card (JetIndex X):ℝ)*(H+T)^2,
    b*((Fintype.card (JetIndex X):ℝ)*H^2+16),?_⟩
  intro n hp σ a L hCap ha hU i c hc
  obtain ⟨_,_,_,hData,_⟩:=actual_physicalOO_geometry hd hp (X i) σ a (hCap i) ha hU
  obtain ⟨hA,hc4,hBound⟩:=hData c hc
  have hObs(j:JetIndex X):‖jetObservation X n σ j c‖≤H:=by
    have hJ:=actual_return_jet_cauchy_bound d n j.2.val σ c (hr i) (fun z hz=>
      hBound z (subset_closure (hR i (sphere_subset_closedBall hz))))
    rw[jetObservation,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by dsimp[jetScale];positivity)]
    exact (mul_le_mul_of_nonneg_left hJ (by dsimp[jetScale];positivity)).trans (hHM i j)
  have hSum0:0≤∑j:JetIndex X,‖jetObservation X n σ j c‖^2:=Finset.sum_nonneg fun _ _=>sq_nonneg _
  have hSum:∑j:JetIndex X,‖jetObservation X n σ j c‖^2≤(Fintype.card (JetIndex X):ℝ)*H^2:=by
    calc ∑j:JetIndex X,‖jetObservation X n σ j c‖^2≤∑j:JetIndex X,H^2:=
        Finset.sum_le_sum fun j _=>pow_le_pow_left₀ (norm_nonneg _) (hObs j) _
      _=_:=by simp
  have hErr0:0≤error (fun j:JetIndex X=>j.1) (jetObservation X n σ) (jetTarget X) i c:=by
    dsimp[error];apply Finset.sum_nonneg;intro j hj;split <;> positivity
  have hErr:error (fun j:JetIndex X=>j.1) (jetObservation X n σ) (jetTarget X) i c≤
      (Fintype.card (JetIndex X):ℝ)*(H+T)^2:=by
    dsimp[error]
    calc
      _≤∑j:JetIndex X,(H+T)^2:=by
        apply Finset.sum_le_sum
        intro j hj
        split
        · exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add (hObs j) (hTarget j))) _
        · positivity
      _=_:=by simp
  have hc16:‖c‖^2≤16:=by nlinarith [norm_nonneg c]
  constructor
  · dsimp[weight]
    have he:=mul_le_mul_of_nonneg_left
      (show -(Fintype.card (JetIndex X):ℝ)*(H+T)^2≤
        (∑j:JetIndex X,‖jetObservation X n σ j c‖^2)-
          error (fun j:JetIndex X=>j.1) (jetObservation X n σ) (jetTarget X) i c+‖c‖^2 by
          linarith[sq_nonneg ‖c‖]) hb.le
    nlinarith[he]
  · dsimp[weight]
    exact mul_le_mul_of_nonneg_left (by linarith) hb.le
end GeneralMultibrot.ActualPrimitivePhysicalJetObservationWeights
