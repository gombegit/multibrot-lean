/- Genuine joint ambient extension of a compact path of labeled
configurations. Every time motion is the same finite composition
of explicit local point moves, uniformly supported, with a
jointly continuous inverse. No ambient-motion axiom.
Reconstructed proof draft; fresh kernel validation pending. -/
module
public import GeneralMultibrot.ActualPrimitiveFiniteConfigurationMotion
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex Metric
open scoped Classical
open GeneralMultibrot.ActualPrimitiveFinitePointStep GeneralMultibrot.ActualPrimitiveFiniteConfigurationMotion
namespace GeneralMultibrot.ActualPrimitiveConfigurationMotionFull
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3500000

theorem actual_joint_compact_configuration_motion {B:Type*}[MetricSpace B][CompactSpace B][Nonempty B]
    {n:ℕ}(a:B×unitInterval→Fin n→ℂ)
    (ha:∀i,Continuous (fun q=>a q i))(hi:∀q,Injective (a q))
    (b₀:B)(hBase:∀t:unitInterval,∀i,a (b₀,t) i=a (b₀,0) i):
    ∃(H J:B × ℂ→ℂ)(R:ℝ),0<R∧Continuous H∧Continuous J∧
      (∀b z,J (b,H (b,z))=z)∧(∀b z,H (b,J (b,z))=z)∧
      (∀b i,H (b,a (b,0) i)=a (b,1) i)∧
      (∀z,H (b₀,z)=z)∧(∀b z,R≤‖z‖→H (b,z)=z∧J (b,z)=z):=by
  obtain ⟨r,hr,hSep⟩:=actual_motion_separation a ha hi
  obtain ⟨N,hN,hStep⟩:=actual_motion_uniform_time_step a ha hr
  let H:B × ℂ→ℂ:=fun p=>composeMoves r N a p.1 N p.2
  have hH:Continuous H:=composeMoves_cont a ha r N N
  have hHomeo(b:B):IsHomeomorph (fun z=>H (b,z)):=
    composeMoves_homeo a hr N hStep N le_rfl b
  have hMarks(b:B)(i:Fin n):H (b,a (b,0) i)=a (b,1) i:=by
    have h:=composeMoves_points a hr N hStep hSep N le_rfl b i
    rwa[time_final hN] at h
  have hBase':∀k:ℕ,∀z:ℂ,composeMoves r N a b₀ k z=z:=by
    intro k
    induction k with
    |zero=>intro z;rfl
    |succ k ih=>
      intro z
      change move r n (a (b₀,time N k)) (a (b₀,time N (k+1))) (composeMoves r N a b₀ k z)=z
      have hEq:a (b₀,time N k)=a (b₀,time N (k+1)):=by ext i;exact (hBase _ _).trans (hBase _ _).symm
      rw[hEq,move_same,ih];rfl
  let S:Set ℂ:=⋃i:Fin n,range (fun q=>a q i)
  have hS:IsCompact S:=isCompact_iUnion fun i=>isCompact_range (ha i)
  obtain ⟨M,hM⟩:=hS.isBounded.exists_norm_le
  let R:=max M 0+r+1
  have hR:0<R:=by dsimp[R];positivity
  have hFar(b:B)(z:ℂ)(hz:R≤‖z‖):H (b,z)=z:=by
    apply composeMoves_off a hr N N b z
    intro t i
    have hN:‖a (b,t) i‖≤M:=hM _ (mem_iUnion.2 ⟨i,mem_range_self _⟩)
    have hT:=norm_add_le (z-a (b,t) i) (a (b,t) i)
    rw[sub_add_cancel,←dist_eq_norm] at hT
    dsimp[R] at hz
    linarith[le_max_left M 0]
  let P:B × ℂ→B × ℂ:=fun p=>(p.1,H p)
  have hP:Continuous P:=continuous_fst.prodMk hH
  have hI:Injective P:=by
    rintro ⟨b,z⟩ ⟨b',z'⟩ h
    have hbb:b=b':=congrArg Prod.fst h
    subst b'
    exact Prod.ext rfl ((hHomeo b).injective (congrArg Prod.snd h))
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
    · have hN:=hR' _ (mem_image_of_mem Prod.snd hq)
      change ‖H q‖≤R' at hN
      rw[hFar q.1 q.2 he] at hN
      exact hN.trans (le_max_right _ _)
    · exact (le_of_lt (lt_of_not_ge he)).trans (le_max_left _ _)
  let E: B × ℂ≃ₜB × ℂ:=(Equiv.ofBijective P ⟨hI,hSur⟩).toHomeomorphOfContinuousClosed hP hProper.isClosedMap
  let J:B × ℂ→ℂ:=fun p=>(E.symm p).2
  have hJ:Continuous J:=continuous_snd.comp E.symm.continuous
  have hEfst(p:B × ℂ):(E p).1=p.1:=rfl
  have hInvfst(p:B × ℂ):(E.symm p).1=p.1:=by
    calc
      _=(E (E.symm p)).1:=(hEfst _).symm
      _=_:=congrArg Prod.fst (E.apply_symm_apply p)
  refine ⟨H,J,R,hR,hH,hJ,?_,?_,hMarks,hBase' N,?_⟩
  · intro b z
    change (E.symm (E (b,z))).2=z
    rw[E.symm_apply_apply]
  · intro b z
    have hEq:(b,J (b,z))=E.symm (b,z):=Prod.ext (hInvfst (b,z)).symm rfl
    change (E (b,J (b,z))).2=z
    rw[hEq,E.apply_symm_apply]
  · intro b z hz
    have he:=hFar b z hz
    refine ⟨he,?_⟩
    have hEq:E (b,z)=(b,z):=Prod.ext rfl he
    have hJ':E.symm (b,z)=(b,z):=by
      exact E.symm_apply_eq.2 hEq.symm
    exact congrArg Prod.snd hJ'

end GeneralMultibrot.ActualPrimitiveConfigurationMotionFull
