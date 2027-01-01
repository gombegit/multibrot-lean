/- Upgrade the genuine compact-corridor subsequence scalar conclusions
to the uniform *one fixed model label* boundary patch. The finite
atlas is chosen for that label, so neither its size nor the scalar
comparison constant need be uniform over the whole model boundary.
Actual roots are retained in the chosen physical parameter component.
Source only. -/
module
public import GeneralMultibrot.ActualPrimitiveFiniteChartLocalization
public import GeneralMultibrot.ActualPrimitiveCommonObservationWeights
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Classical BigOperators
open GeneralMultibrot.ActualPrimitiveFiniteChartLocalization
open GeneralMultibrot.ActualPrimitiveCommonObservationWeights
open GeneralMultibrot.UnboundedDiskMetric.Pick
namespace GeneralMultibrot.ActualPrimitiveSequentialScalarPatchBudget
set_option maxHeartbeats 5000000

/-- The observation weight has a common explicit range on all actual
covered chart domains once their observation vectors and physical
parameters have a common norm cap. -/
theorem actual_uniform_chart_observation_weight_bounds
    {I J:Type*}[Fintype J][DecidableEq I](group:J→I)(obs:J→ℂ→ℂ)(target:J→ℂ)
    {A R b:ℝ}(hA:0≤A)(hR:0≤R)(hb:0<b){z:ℂ}
    (hz:‖z‖≤R)(hObs:∀j,‖obs j z‖≤A)(hTarget:∀j,‖target j‖≤A)(i:I):
    -b*((Fintype.card J:ℝ)*(2*A)^2)≤weight group obs target b i z∧
      weight group obs target b i z≤b*((Fintype.card J:ℝ)*A^2+R^2):=by
  classical
  have hS0:0≤∑j,‖obs j z‖^2:=Finset.sum_nonneg fun _ _=>sq_nonneg _
  have hS:∑j,‖obs j z‖^2≤(Fintype.card J:ℝ)*A^2:=by
    calc
      ∑j,‖obs j z‖^2≤∑_j:J,A^2:=Finset.sum_le_sum
        (fun j _=>pow_le_pow_left₀ (norm_nonneg _) (hObs j) 2)
      _=(Fintype.card J:ℝ)*A^2:=by simp
  have hE0:0≤error group obs target i z:=by
    unfold error
    apply Finset.sum_nonneg
    intro j _
    split_ifs <;> positivity
  have hE:error group obs target i z≤(Fintype.card J:ℝ)*(2*A)^2:=by
    unfold error
    calc
      ∑j,(if group j=i then ‖obs j z-target j‖^2 else 0)≤∑_j:J,(2*A)^2:=by
        apply Finset.sum_le_sum
        intro j _
        split_ifs with he
        · exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
            (by linarith[hObs j,hTarget j])) 2
        · exact sq_nonneg _
      _=(Fintype.card J:ℝ)*(2*A)^2:=by simp
  have hZ:‖z‖^2≤R^2:=pow_le_pow_left₀ (norm_nonneg _) hz 2
  unfold weight
  constructor
  · have h:-((Fintype.card J:ℝ)*(2*A)^2)≤
        (∑j,‖obs j z‖^2)-error group obs target i z+‖z‖^2:=by
      linarith[sq_nonneg ‖z‖]
    simpa only[mul_neg,neg_mul] using mul_le_mul_of_nonneg_left h hb.le
  · exact mul_le_mul_of_nonneg_left (by linarith) hb.le

/-- Upgrade a subsequential, uniform-in-the-sequence germ comparison
to one transfer constant for the fixed finite model-label atlas.
A failed transfer at size 1/(j+1) produces a genuine sequence of
vanishing residuals. Its cofinal good subsequence contradicts failure.
No compactness of the physical parameter index is postulated. -/
theorem actual_uniform_scalar_transfer_from_cofinal_sequences
    {X I J:Type*}[Fintype J][DecidableEq I]
    (O:X→I→Set ℂ)(Ψ:X→I→ℂ→ℂ)
    (group:J→I)(obs:X→J→ℂ→ℂ)(target:J→ℂ)
    (hSeq:∀(idx:ℕ→X)(i:ℕ→I)(z:ℕ→ℂ),
      (∀n,z n∈frontier (O (idx n) (i n)))→
      Tendsto (fun n=>‖Ψ (idx n) (i n) (z n)‖) atTop (𝓝 0)→
      ∃κ:ℝ,0<κ∧∃s:ℕ→ℕ,Tendsto s atTop atTop∧
      ∀ᶠ k in atTop,∃j,z (s k)∈O (idx (s k)) j∧
        3≤error group (obs (idx (s k))) target (i (s k)) (z (s k))∧
        error group (obs (idx (s k))) target j (z (s k))≤1∧
        ∀ᶠ w in 𝓝 (z (s k)),‖Ψ (idx (s k)) j w‖≤κ*‖Ψ (idx (s k)) (i (s k)) w‖):
    ∃κ:ℝ,0<κ∧∀idx i z,z∈frontier (O idx i)→‖Ψ idx i z‖<1/κ→
      ∃j,z∈O idx j∧3≤error group (obs idx) target i z∧
        error group (obs idx) target j z≤1∧
        ∀ᶠ w in 𝓝 z,‖Ψ idx j w‖≤κ*‖Ψ idx i w‖:=by
  classical
  by_contra h
  have hBad(n:ℕ):∃idx:X,∃i:I,∃z:ℂ,z∈frontier (O idx i)∧
      ‖Ψ idx i z‖<1/((n:ℝ)+1)∧
      ¬(∃j,z∈O idx j∧3≤error group (obs idx) target i z∧
        error group (obs idx) target j z≤1∧
        ∀ᶠ w in 𝓝 z,‖Ψ idx j w‖≤((n:ℝ)+1)*‖Ψ idx i w‖):=by
    by_contra hbad
    apply h
    refine ⟨(n:ℝ)+1,by positivity,?_⟩
    intro idx i z hz hs
    by_contra hFail
    exact hbad ⟨idx,i,z,hz,hs,hFail⟩
  choose idx i z hz hSmall hb using hBad
  have hLim:Tendsto (fun n=>‖Ψ (idx n) (i n) (z n)‖) atTop (𝓝 0):=
    squeeze_zero (fun n=>norm_nonneg _) (fun n=>(hSmall n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨κ,hκ,s,hs,hT⟩:=hSeq idx i z hz hLim
  obtain ⟨N,hN⟩:=exists_nat_ge κ
  have hsN:∀ᶠ k in atTop,N≤s k:=hs.eventually (eventually_ge_atTop N)
  obtain ⟨k,hk,hsK⟩:=(hT.and hsN).exists
  obtain ⟨j,hj,hE,hEj,hCmp⟩:=hk
  apply hb (s k)
  refine ⟨j,hj,hE,hEj,?_⟩
  have hNle:(N:ℝ)≤(s k:ℝ):=by exact_mod_cast hsK
  have hκ':κ≤(s k:ℝ)+1:=hN.trans (hNle.trans (by linarith))
  filter_upwards[hCmp] with w hw
  exact hw.trans (mul_le_mul_of_nonneg_right hκ' (norm_nonneg _))

/-- Upgrade actual selected-smallness along a cofinal subsequence of
every sequence of regular boundary labels tending to y into a
uniform neighborhood of that ONE model coefficient. -/
theorem actual_selected_smallness_patch_from_sequences
    {X I Y:Type*}[PseudoMetricSpace Y](T:X→Type*)
    (label:∀i,T i→Y)(point:∀i,T i→ℂ)
    (O:X→I→Set ℂ)(Ψ:X→I→ℂ→ℂ)(y:Y)
    (hSeq:∀(idx:ℕ→X)(x:∀n,T (idx n)),
      Tendsto (fun n=>label (idx n) (x n)) atTop (𝓝 y)→
      ∃s:ℕ→ℕ,Tendsto s atTop atTop∧∀ε>0,∀ᶠ k in atTop,∃i:I,
        point (idx (s k)) (x (s k))∈closure (O (idx (s k)) i)∧
        ‖Ψ (idx (s k)) i (point (idx (s k)) (x (s k)))‖<ε):
    ∀ε>0,∃V:Set Y,IsOpen V∧y∈V∧∀idx (x:T idx),label idx x∈V→
      ∃i:I,point idx x∈closure (O idx i)∧‖Ψ idx i (point idx x)‖<ε:=by
  classical
  intro ε hε
  by_contra h
  let r:ℕ→ℝ:=fun n=>1/((n:ℝ)+1)
  have hr(n:ℕ):0<r n:=by dsimp[r];positivity
  have hBad(n:ℕ):∃idx:X,∃x:T idx,label idx x∈ball y (r n)∧
      ¬(∃i:I,point idx x∈closure (O idx i)∧‖Ψ idx i (point idx x)‖<ε):=by
    by_contra hbad
    apply h
    refine ⟨ball y (r n),isOpen_ball,mem_ball_self (hr n),?_⟩
    intro idx x hx
    by_contra hFail
    exact hbad ⟨idx,x,hx,hFail⟩
  choose idx x hx hb using hBad
  have hR:Tendsto r atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
  have hLim:Tendsto (fun n=>label (idx n) (x n)) atTop (𝓝 y):=by
    apply Metric.tendsto_nhds.2
    intro q hq
    filter_upwards[hR.eventually_lt_const hq] with n hn
    exact (mem_ball.1 (hx n)).trans hn
  obtain ⟨s,hs,hGood⟩:=hSeq idx x hLim
  obtain ⟨k,hk⟩:=(hGood ε hε).exists
  exact hb (s k) hk

/-- Combined final hLocal for one fixed model label. All weighted
scalar hypotheses are the actual fixed finite atlas packet. The only
sequence hypotheses are selected-smallness and germ-comparison
along genuine cofinal physical subsequences, precisely the
two conclusions needed from compact corridor + scalar convergence. -/
theorem actual_local_scalar_patch_from_cofinal_sequences
    {X I J Y:Type*}[Fintype I][Nonempty I][DecidableEq I][Fintype J][PseudoMetricSpace Y]
    (T:X→Type*)(label:∀i,T i→Y)(point:∀i,T i→ℂ)(y:Y)
    (U:X→Set ℂ)(g:X→ℂ→ℂ)(hU:∀x,IsOpen (U x))
    (hg:∀x,DifferentiableOn ℂ (g x) (U x))(hgi:∀x,InjOn (g x) (U x))
    (hDisk:∀x,MapsTo (g x) (U x) (ball 0 1))
    (C:X→Finset ℂ)(hC:∀x z,z∈C x→z∈U x){m:ℕ}(hCard:∀x,(C x).card≤m)
    (O V:X→I→Set ℂ)(Ψ:X→I→ℂ→ℂ)
    (hO:∀x i,IsOpen (O x i))(hComp:∀x i,IsCompact (closure (O x i)))
    (hNCl:∀x i,(closure (O x i)).Nonempty)(hV:∀x i,IsOpen (V x i))
    (hOV:∀x i,closure (O x i)⊆V x i)(hVU:∀x i,V x i⊆U x)
    (hΨ:∀x i,AnalyticOnNhd ℂ (Ψ x i) (V x i))
    (hIso:∀x i z,z∈V x i→¬∀ᶠ w in 𝓝 z,Ψ x i w=0)
    (hZero:∀x i z,z∈V x i→Ψ x i z=0→z∈C x∧
      ∃k:ℕ,analyticOrderAt (Ψ x i) z=k∧k≤m)
    (group:J→I)(obs:X→J→ℂ→ℂ)(target:J→ℂ)
    (hObs:∀x j,AnalyticOnNhd ℂ (obs x j) (U x))
    {A R:ℝ}(hA:0≤A)(hR:0≤R)
    (hObsB:∀x i z,z∈closure (O x i)→∀j,‖obs x j z‖≤A)
    (hTarget:∀j,‖target j‖≤A)(hParam:∀x i z,z∈closure (O x i)→‖z‖≤R)
    (hTransSeq:∀(idx:ℕ→X)(i:ℕ→I)(z:ℕ→ℂ),
      (∀n,z n∈frontier (O (idx n) (i n)))→
      Tendsto (fun n=>‖Ψ (idx n) (i n) (z n)‖) atTop (𝓝 0)→
      ∃κ:ℝ,0<κ∧∃s:ℕ→ℕ,Tendsto s atTop atTop∧
      ∀ᶠ k in atTop,∃j,z (s k)∈O (idx (s k)) j∧
        3≤error group (obs (idx (s k))) target (i (s k)) (z (s k))∧
        error group (obs (idx (s k))) target j (z (s k))≤1∧
        ∀ᶠ w in 𝓝 (z (s k)),‖Ψ (idx (s k)) j w‖≤κ*‖Ψ (idx (s k)) (i (s k)) w‖)
    (hSelectSeq:∀(idx:ℕ→X)(x:∀n,T (idx n)),
      Tendsto (fun n=>label (idx n) (x n)) atTop (𝓝 y)→
      ∃s:ℕ→ℕ,Tendsto s atTop atTop∧∀ε>0,∀ᶠ k in atTop,∃i:I,
        point (idx (s k)) (x (s k))∈closure (O (idx (s k)) i)∧
        ‖Ψ (idx (s k)) i (point (idx (s k)) (x (s k)))‖<ε):
    ∃V₀:Set Y,IsOpen V₀∧y∈V₀∧∀idx (x:T idx),label idx x∈V₀→
      ∃c∈C idx,‖φ (g idx c) (g idx (point idx x))‖<1/2:=by
  classical
  obtain ⟨κ,hκ,hTransfer⟩:=actual_uniform_scalar_transfer_from_cofinal_sequences O Ψ group obs target hTransSeq
  let b:=κ+1
  have hb:0<b:=by dsimp[b];linarith
  have hExp:κ<Real.exp (2*b):=by
    have h:=Real.add_one_le_exp (2*b)
    dsimp[b] at h
    linarith
  let Wlo:ℝ:=-b*((Fintype.card J:ℝ)*(2*A)^2)
  let Whi:ℝ:=b*((Fintype.card J:ℝ)*A^2+R^2)
  let ε:ℝ:=(1/2:ℝ)^(m*m)/(κ*Real.exp Whi/Real.exp Wlo)
  have hε:0<ε:=by dsimp[ε];positivity
  obtain ⟨V₀,hVo,hyV,hSmall⟩:=actual_selected_smallness_patch_from_sequences T label point O Ψ y hSelectSeq ε hε
  refine ⟨V₀,hVo,hyV,?_⟩
  intro idx x hx
  obtain ⟨i,hi,hεx⟩:=hSmall idx x hx
  have hWlo:∀i z,z∈closure (O idx i)→Wlo≤weight group (obs idx) target b i z:=fun i z hz=>
    (actual_uniform_chart_observation_weight_bounds group (obs idx) target hA hR hb (hParam idx i z hz)
      (hObsB idx i z hz) hTarget i).1
  have hWhi:∀i z,z∈closure (O idx i)→weight group (obs idx) target b i z≤Whi:=fun i z hz=>
    (actual_uniform_chart_observation_weight_bounds group (obs idx) target hA hR hb (hParam idx i z hz)
      (hObsB idx i z hz) hTarget i).2
  exact actual_finite_chart_localization (hU idx) (hg idx) (hgi idx) (hDisk idx) (C idx) (hC idx) (hCard idx)
    (O idx) (V idx) (Ψ idx) (hO idx) (hComp idx) (hNCl idx) (hV idx) (hOV idx) (hVU idx)
    (hΨ idx) (hIso idx) (hZero idx) group (obs idx) target (hObs idx) hb hκ hExp hWlo hWhi
    (hTransfer idx) (by norm_num:0<(1/2:ℝ)) (by norm_num: (1/2:ℝ)≤1) i (point idx x) hi hεx

end GeneralMultibrot.ActualPrimitiveSequentialScalarPatchBudget
