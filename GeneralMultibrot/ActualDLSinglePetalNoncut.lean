/- Removing a true noncut tip of the single incident compact petal
does not disconnect the entire finite connected petal union.
Repeated indexing of the same physical petal is allowed. Thus
one need not identify all ordinary directions of a dividing cusp;
the specific beta-preimage attachment is a genuine noncut tip. -/
module
public import GeneralMultibrot.ActualFiniteGapDensity
public import GeneralMultibrot.ActualPhaseAInnerNoCut
public import GeneralMultibrot.ActualHybridRepellingInfiniteTransfer
public import GeneralMultibrot.ActualGRLocalReturnShrink
public import GeneralMultibrot.ActualLittleFillProperties
@[expose] public section
noncomputable section
open Set Function Topology Filter
open GeneralMultibrot.ActualFiniteGapDensity GeneralMultibrot.ActualPhaseAInnerNoCut
open GeneralMultibrot.ActualHybridRepellingInfiniteTransfer
open GeneralMultibrot.ActualGRLocalReturnShrink GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualLittleFillProperties GeneralMultibrot.ActualHybridPeriodicAccess
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualBetaPreimageNoncut
open GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualLittleConnected
open GeneralMultibrot.PolynomialCovering GeneralMultibrot.RepellingLandingMotion
namespace GeneralMultibrot.ActualDLSinglePetalNoncut
set_option maxHeartbeats 2000000

/-- Genuine finite overlapping connected compact union with one
physical set incident to x (possibly repeated as labels), noncut
at x inside that set. Its entire union is noncut at x. -/
theorem actual_finite_single_petal_noncut {ι:Type*}[Fintype ι]
    (K:ι→Set ℂ)(hK:∀i,IsCompact (K i))(hKp:∀i,IsPreconnected (K i))
    (hKn:∀i,(K i).Nontrivial)(hU:IsPreconnected (⋃i,K i))
    {x:ℂ}{i₀:ι}(hX:x∈K i₀)(hUnique:∀i,x∈K i→K i=K i₀)
    (hNC:IsPreconnected (K i₀\{x})):
    IsPreconnected ((⋃i,K i)\{x}) :=by
  classical
  have hP:∀i,IsPreconnected (K i\{x}):=by
    intro i
    by_cases h:x∈K i
    · rw[hUnique i h];exact hNC
    · have he:K i\{x}=K i:=by ext z;constructor;exact And.left;intro hz;exact ⟨hz,fun he=>h (mem_singleton_iff.1 he ▸ hz)⟩
      rw[he];exact hKp i
  have hDense:∀i,K i⊆closure (K i\{x}):=fun i=>connected_diff_finite_dense (hKp i) (hKn i) (finite_singleton x)
  rw[isPreconnected_iff_subset_of_disjoint_closed]
  intro A B hAc hBc hCover hDis
  let U:=⋃i∈(Finset.univ.filter fun i=>K i\{x}⊆A),K i
  let V:=⋃i∈(Finset.univ.filter fun i=>¬K i\{x}⊆A),K i
  have hUcl:IsClosed U:=((Finset.univ.filter fun i=>K i\{x}⊆A).isCompact_biUnion (fun i _=>hK i)).isClosed
  have hVcl:IsClosed V:=((Finset.univ.filter fun i=>¬K i\{x}⊆A).isCompact_biUnion (fun i _=>hK i)).isClosed
  have hBoth:∀i,K i\{x}⊆A∨K i\{x}⊆B:=by
    intro i
    have hSub:K i\{x}⊆(⋃j,K j)\{x}:=sdiff_subset_sdiff_left (subset_iUnion K i)
    exact (isPreconnected_iff_subset_of_disjoint_closed.1 (hP i)) A B hAc hBc (hSub.trans hCover)
      (eq_empty_iff_forall_notMem.2 fun z hz=>by have h: z∈((⋃j,K j)\{x})∩(A∩B):=⟨hSub hz.1,hz.2⟩;rw[hDis] at h;exact h)
  have hUA:U⊆A:=by
    intro z hz
    obtain ⟨i,hi⟩:=mem_iUnion.1 hz
    obtain ⟨hi,hzi⟩:=mem_iUnion.1 hi
    exact closure_minimal (Finset.mem_filter.1 hi).2 hAc (hDense i hzi)
  have hVB:V⊆B:=by
    intro z hz
    obtain ⟨i,hi⟩:=mem_iUnion.1 hz
    obtain ⟨hi,hzi⟩:=mem_iUnion.1 hi
    exact closure_minimal ((hBoth i).resolve_left (Finset.mem_filter.1 hi).2) hBc (hDense i hzi)
  have hUV:U∪V=⋃i,K i:=by
    ext z;constructor
    · intro hz
      rcases hz with hz|hz
      · obtain ⟨i,hi⟩:=mem_iUnion.1 hz
        obtain ⟨_,hz⟩:=mem_iUnion.1 hi
        exact mem_iUnion.2 ⟨i,hz⟩
      · obtain ⟨i,hi⟩:=mem_iUnion.1 hz
        obtain ⟨_,hz⟩:=mem_iUnion.1 hi
        exact mem_iUnion.2 ⟨i,hz⟩
    · intro hz
      obtain ⟨i,hzi⟩:=mem_iUnion.1 hz
      by_cases h:K i\{x}⊆A
      · exact Or.inl (mem_iUnion.2 ⟨i,mem_iUnion.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _,h⟩,hzi⟩⟩)
      · exact Or.inr (mem_iUnion.2 ⟨i,mem_iUnion.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _,h⟩,hzi⟩⟩)
  have hNo:U∩V=∅:=by
    apply eq_empty_iff_forall_notMem.2
    intro z hz
    obtain ⟨i,hi⟩:=mem_iUnion.1 hz.1
    obtain ⟨hi,hzi⟩:=mem_iUnion.1 hi
    obtain ⟨j,hj⟩:=mem_iUnion.1 hz.2
    obtain ⟨hj,hzj⟩:=mem_iUnion.1 hj
    have he:z=x:=by
      by_contra hn
      have h:z∈((⋃j,K j)\{x})∩(A∩B):=⟨⟨mem_iUnion.2 ⟨i,hzi⟩,hn⟩,hUA hz.1,hVB hz.2⟩
      rw[hDis] at h;exact h
    have hEq:K i=K j:=(hUnique i (he ▸ hzi)).trans (hUnique j (he ▸ hzj)).symm
    exact (Finset.mem_filter.1 hj).2 (hEq ▸ (Finset.mem_filter.1 hi).2)
  have hSide:=isPreconnected_iff_subset_of_disjoint_closed.1 hU U V hUcl hVcl hUV.symm.le
    (by rw[hNo,inter_empty])
  exact hSide.imp (fun h=>(sdiff_subset.trans h).trans hUA) (fun h=>(sdiff_subset.trans h).trans hVB)

/-- All actual return-preimages of a fixed external marked beta
in any genuine little return are noncut within that little fill.
The actual straightening and true fixed external phase transfer
are constructed; no abstract beta assumption. -/
theorem actual_fixed_access_preimage_noncut {d n s:ℕ}(hd:2≤d)(hn:0<n)
    {c b x:ℂ}(hc:c∈RepellingInfinite d)(P:MarkedReturnData d n c)
    (hb:b∈littleFill P.L)(hx:x∈littleFill P.L)
    (hbFix:(criticalIter d c)^[n] b=b)
    (hxB:((criticalIter d c)^[n])^[s] x=b)
    {A:ℝ}(hA:A∈landingAngles d hd c b)(hAP:(phaseAngle A)^(d^n)=phaseAngle A):
    IsPreconnected (littleFill P.L\{x}):=by
  let F:ℂ→ℂ:=(criticalIter d c)^[n]
  obtain ⟨a,ha,J,V₀,hJ0,hJc,hJi,hVo,hKV,hVU,hConj,hImg,hOpen⟩:=
    actual_repellingInfinite_little_return_straightens hd hn hc P.L P.component P.connected P.bounded P.full P.skip P.zero
  let g:=criticalIter d a
  have hBfix:g (J b)=J b:=by change criticalIter d a (J b)=J b;rw[←hConj b (hKV hb),hbFix]
  have hJIter(t:ℕ)(z:ℂ)(hz:z∈littleFill P.L):J (F^[t] z)=g^[t] (J z):=by
    induction t with
    | zero=>rfl
    | succ t ih=>rw[iterate_succ_apply',iterate_succ_apply',hConj _ (hKV ((show MapsTo F (littleFill P.L) (littleFill P.L) from fun z hz=>littleFill_return_invariant P.L hz).iterate t hz)),ih]
  have hxB':g^[s] (J x)=J b:=(hJIter s x hx).symm.trans (congrArg J hxB)
  obtain ⟨u,hu,huP,_,huRay⟩:=hybrid_periodic_ray_transfer (m:=1) hd hn one_pos hc.1 ha.1 P.L
    hJc hJi hVo hKV hVU hConj hImg hb (norm_phaseAngle A) (by rw[Nat.mul_one];exact hAP) hA
  obtain ⟨θ,hθ⟩:=exists_real_angle hu
  have hθP:(phaseAngle θ)^d=phaseAngle θ:=by rw[hθ];simpa only[pow_one] using huP
  have hθRay:θ∈landingAngles d hd a (J b):=by
    change Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) a (phaseAngle θ)) _ _
    rw[hθ];exact huRay
  have hbNe:J b≠0:=by
    intro he
    have h0:g 0=0:=he ▸ hBfix
    have hEq:criticalOrbit d a 1=criticalOrbit d a 0:=h0
    exact Nat.one_ne_zero (ha.2.2 hEq)
  have hbReg:J b∉criticalValueSet d a s:=not_mem_criticalValueSet_iff.2
    (fun k hk _=> (critical_orbit_cannot_meet_preperiodic ha (m:=0) (n:=1) one_pos
      (by simpa only[orbitPoint,iterate_zero,id_eq,iterate_one] using hBfix) k).symm)
  have hxK:J x∈filledJuliaSet d a:=hImg ▸ mem_image_of_mem _ hx
  have hNC:=beta_preimage_noncut hd ha.1 hbNe hBfix hθRay hθP hxK hxB' hbReg
  obtain ⟨hKc,_,_,_⟩:=actual_little_fill_geometry hd hn P.L P.component P.bounded P.full P.skip P.zero
  have hKV':littleFill P.L⊆P.L.V:=(littleFill_subset_U P.L).trans (subset_closure.trans P.L.closureIn)
  exact noncut_transfer_compact_image hKc (hJc.mono hKV') (hJi.mono hKV') hImg hx hNC

end GeneralMultibrot.ActualDLSinglePetalNoncut
