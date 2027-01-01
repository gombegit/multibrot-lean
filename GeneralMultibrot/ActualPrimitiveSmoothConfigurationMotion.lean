/- The same genuine finite configuration motion construction with
smooth flat-inner bumps. In addition to the joint topological
motion we retain QC and literal translation germs at every mark. -/
module
public import GeneralMultibrot.ActualPrimitiveSmoothMarkedStep
public import GeneralMultibrot.ActualPrimitiveFiniteConfigurationMotion
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated

@[expose] public section
noncomputable section
open Set Filter Topology Function Complex Metric
open scoped Classical
open NoWanderingDomains GeneralMultibrot.ActualPrimitiveSmoothMarkedBump
open GeneralMultibrot.ActualPrimitiveSmoothMarkedStep
open GeneralMultibrot.ActualPrimitiveFiniteConfigurationMotion
open GeneralMultibrot.ActualUniformGRTubingQC
open GeneralMultibrot.ActualAKLSPolynomialQCLift
namespace GeneralMultibrot.ActualPrimitiveSmoothConfigurationMotion
set_option autoImplicit false
set_option maxHeartbeats 6000000

variable {B:Type*}[MetricSpace B][CompactSpace B][Nonempty B] {n:ℕ}
variable {r:ℝ}(C:Cut r)
variable (a:B×unitInterval→Fin n→ℂ)
variable (ha:∀i,Continuous (fun q=>a q i))

def compose (N:ℕ)(b:B):ℕ→ℂ→ℂ
  | 0 => id
  | k+1 => move C n (a (b,time N k)) (a (b,time N (k+1)))∘compose N b k

include ha in
theorem compose_cont(N k:ℕ):Continuous (fun q:B × ℂ=>compose C a N q.1 k q.2):=by
  induction k with
  |zero=>exact continuous_snd
  |succ k ih=>
    let x:B→Fin n→ℂ:=fun b=>a (b,time N k)
    let y:B→Fin n→ℂ:=fun b=>a (b,time N (k+1))
    have hx(i:Fin n):Continuous (fun b=>x b i):=(ha i).comp (continuous_id.prodMk continuous_const)
    have hy(i:Fin n):Continuous (fun b=>y b i):=(ha i).comp (continuous_id.prodMk continuous_const)
    exact (move_continuous C n x y hx hy).comp (continuous_fst.prodMk ih)

theorem compose_qc(N:ℕ)
    (hStep:∀b:B,∀k<N,∀i:Fin n,dist (a (b,time N (k+1)) i) (a (b,time N k) i)≤C.δ):
    ∀k≤N,∀b:B,∃β:BeltramiCoeff,IsQCAnalytic (compose C a N b k) β:=by
  intro k;induction k with
  |zero=>
    intro hk b
    obtain ⟨β,hβ,_⟩:=actual_affine_QC_one (a:=1) one_ne_zero 0
    exact ⟨β,by simpa[compose] using! hβ⟩
  |succ k ih=>
    intro hk b
    obtain ⟨β,hβ⟩:=move_qc C n (a (b,time N k)) (a (b,time N (k+1))) (hStep b k (by omega))
    obtain ⟨γ,hγ⟩:=ih (by omega) b
    obtain ⟨δ,hδ,_⟩:=actual_qc_comp_bound hβ hγ
    exact ⟨δ,hδ⟩

theorem compose_translation (hr:0<r)(N:ℕ)
    (hStep:∀b:B,∀k<N,∀i:Fin n,dist (a (b,time N (k+1)) i) (a (b,time N k) i)≤C.δ)
    (hSep:∀q i j,i≠j→2*r≤dist (a q i) (a q j)):
    ∀k≤N,∀b:B,∀i:Fin n,
      compose C a N b k =ᶠ[𝓝 (a (b,0) i)] fun z=>z+a (b,time N k) i-a (b,0) i:=by
  intro k;induction k with
  |zero=>intro hk b i;apply Eventually.of_forall;intro z;simp[compose,time_zero]
  |succ k ih=>
    intro hk b i
    let P:=compose C a N b k
    have hP:=ih (by omega) b i
    have hP0:P (a (b,0) i)=a (b,time N k) i:=by simpa[P] using hP.self_of_nhds
    obtain ⟨β,hβ⟩:=compose_qc C a N hStep k (by omega) b
    have hT:Tendsto P (𝓝 (a (b,0) i)) (𝓝 (a (b,time N k) i)):=by
      rw[←hP0];exact hβ.1.1.continuous.continuousAt
    have hNext:=move_mark_translation C hr n (a (b,time N k)) (a (b,time N (k+1)))
      (hStep b k (by omega)) (hSep (b,time N k)) i
    filter_upwards[hP,hNext.comp_tendsto hT] with z hz hNextz
    change move C n (a (b,time N k)) (a (b,time N (k+1))) (P z)=_
    simp only [Function.comp_apply] at hNextz
    rw[hNextz];unfold P;rw[hz];ring

theorem compose_off(N k:ℕ)(b:B)(z:ℂ)
    (hOff:∀t:unitInterval,∀i:Fin n,r≤dist z (a (b,t) i)):
    compose C a N b k z=z:=by
  induction k with
  |zero=>rfl
  |succ k ih=>
    change move C n (a (b,time N k)) (a (b,time N (k+1))) (compose C a N b k z)=z
    rw[ih,move_off C n _ _ _ (hOff (time N k))]

include ha in
/-- A smooth QC motion for the whole family, with common compact
support and exact translation germs on the finite original marks. -/
theorem actual_joint_smooth_configuration_motion
    (hi:∀q,Injective (a q))(b₀:B)
    (hBase:∀t:unitInterval,∀i,a (b₀,t) i=a (b₀,0) i):
    ∃(H J:B × ℂ→ℂ)(R:ℝ),0<R∧Continuous H∧Continuous J∧
    (∀b z,J (b,H (b,z))=z)∧(∀b z,H (b,J (b,z))=z)∧
    (∀b,∃β:BeltramiCoeff,IsQCAnalytic (fun z=>H (b,z)) β)∧
    (∀b i,(fun z=>H (b,z))=ᶠ[𝓝 (a (b,0) i)] fun z=>z+a (b,1) i-a (b,0) i)∧
    (∀z,H (b₀,z)=z)∧
    (∀b z,R≤‖z‖→H (b,z)=z∧J (b,z)=z):=by
  obtain ⟨r,hr,hSep⟩:=actual_motion_separation a ha hi
  obtain ⟨C⟩:=actual_smooth_marked_cut hr
  obtain ⟨N,hN,hStep0⟩:=actual_motion_uniform_time_step a ha (r:=2*C.δ) (by linarith[C.δpos])
  have hStep:∀b:B,∀k<N,∀i:Fin n,dist (a (b,time N (k+1)) i) (a (b,time N k) i)≤C.δ:=by
    intro b k hk i
    have h:=hStep0 b k hk i
    linarith
  let H:B × ℂ→ℂ:=fun q=>compose C a N q.1 N q.2
  have hH:Continuous H:=compose_cont C a ha N N
  have hQc(b:B):∃β:BeltramiCoeff,IsQCAnalytic (fun z=>H (b,z)) β:=compose_qc C a N hStep N le_rfl b
  have hHomeo(b:B):IsHomeomorph (fun z=>H (b,z)):= (Classical.choose_spec (hQc b)).1.1
  have hGerm(b:B)(i:Fin n):(fun z=>H (b,z))=ᶠ[𝓝 (a (b,0) i)] fun z=>z+a (b,1) i-a (b,0) i:=by
    have h:=compose_translation C a hr N hStep hSep N le_rfl b i
    rwa[time_final hN] at h
  have hBase':∀k:ℕ,∀z,compose C a N b₀ k z=z:=by
    intro k;induction k with
    |zero=>intro z;rfl
    |succ k ih=>
      intro z
      change move C n (a (b₀,time N k)) (a (b₀,time N (k+1))) (compose C a N b₀ k z)=z
      have he:a (b₀,time N k)=a (b₀,time N (k+1)):=by ext i;exact (hBase _ _).trans (hBase _ _).symm
      rw[he,move_same C,ih];rfl
  let S:Set ℂ:=⋃i:Fin n,range (fun q=>a q i)
  have hS:IsCompact S:=isCompact_iUnion fun i=>isCompact_range (ha i)
  obtain ⟨M,hM⟩:=hS.isBounded.exists_norm_le
  let R:=max M 0+r+1
  have hR:0<R:=by dsimp[R];positivity
  have hFar(b:B)(z:ℂ)(hz:R≤‖z‖):H (b,z)=z:=by
    apply compose_off C a N N b z
    intro t i
    have hN':‖a (b,t) i‖≤M:=hM _ (mem_iUnion.2 ⟨i,mem_range_self _⟩)
    have hT:=norm_add_le (z-a (b,t) i) (a (b,t) i)
    rw[sub_add_cancel,←dist_eq_norm] at hT
    dsimp[R] at hz
    linarith[le_max_left M 0]
  let P:B × ℂ→B × ℂ:=fun q=>(q.1,H q)
  have hP:Continuous P:=continuous_fst.prodMk hH
  have hInj:Injective P:=by
    rintro ⟨b,z⟩ ⟨b',z'⟩ h
    have he:b=b':=congrArg Prod.fst h
    subst b';exact Prod.ext rfl ((hHomeo b).injective (congrArg Prod.snd h))
  have hSur:Surjective P:=by
    rintro ⟨b,w⟩
    obtain ⟨z,hz⟩:=(hHomeo b).surjective w
    exact ⟨(b,z),Prod.ext rfl hz⟩
  have hProper:IsProperMap P:=by
    refine isProperMap_iff_isCompact_preimage.2 ⟨hP,fun A hA=>?_⟩
    obtain ⟨R',hR'⟩:=(hA.image continuous_snd).isBounded.exists_norm_le
    let D:Set (B × ℂ):=univ×ˢclosedBall 0 (max R R')
    have hD:IsCompact D:=isCompact_univ.prod (isCompact_closedBall _ _)
    refine hD.of_isClosed_subset (hA.isClosed.preimage hP) ?_
    intro q hq
    refine ⟨mem_univ _,mem_closedBall_zero_iff.2 ?_⟩
    by_cases he:R≤‖q.2‖
    · have h:=hR' _ (mem_image_of_mem Prod.snd hq)
      change ‖H q‖≤R' at h
      rw[hFar q.1 q.2 he] at h
      exact h.trans (le_max_right _ _)
    · exact (le_of_lt (lt_of_not_ge he)).trans (le_max_left _ _)
  let E:B × ℂ≃ₜB × ℂ:=(Equiv.ofBijective P ⟨hInj,hSur⟩).toHomeomorphOfContinuousClosed hP hProper.isClosedMap
  let J:B × ℂ→ℂ:=fun q=>(E.symm q).2
  have hJ:Continuous J:=continuous_snd.comp E.symm.continuous
  have hInvfst(q:B × ℂ):(E.symm q).1=q.1:=by
    change (E (E.symm q)).1=q.1
    rw[E.apply_symm_apply]
  refine ⟨H,J,R,hR,hH,hJ,?_,?_,hQc,hGerm,hBase' N,?_⟩
  · intro b z;change (E.symm (E (b,z))).2=z;rw[E.symm_apply_apply]
  · intro b z
    have hEq:(b,J (b,z))=E.symm (b,z):=Prod.ext (hInvfst (b,z)).symm rfl
    change (E (b,J (b,z))).2=z
    rw[hEq,E.apply_symm_apply]
  · intro b z hz
    have he:=hFar b z hz
    refine ⟨he,?_⟩
    have hEq:E (b,z)=(b,z):=Prod.ext rfl he
    exact congrArg Prod.snd (E.symm_apply_eq.2 hEq.symm)

end GeneralMultibrot.ActualPrimitiveSmoothConfigurationMotion
