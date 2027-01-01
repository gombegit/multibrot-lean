/- Exact topological local finite degrees at compact physical cores,
and their true composition. All counts are of the actual confined
inverse fibers; no critical multiplicity is inferred from an
average sheet count or a symbolic path. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoCycleMarkData
public import GeneralMultibrot.ActualPrimitivePseudoRegularCover
public import GeneralMultibrot.ActualPrimitiveConfinedNeighborhood
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex Metric Bornology
open scoped Classical
open GeneralMultibrot GeneralMultibrot.ActualPrimitivePseudoCoreParts
open GeneralMultibrot.ActualPrimitivePseudoCycleMarkData GeneralMultibrot.ActualPrimitivePseudoRegularCover
open GeneralMultibrot.ActualPrimitiveCycleIndex GeneralMultibrot.ActualPrimitiveConfinedNeighborhood
namespace GeneralMultibrot.ActualPrimitiveConfinedDegrees
set_option maxHeartbeats 4300000
set_option Elab.async false
set_option autoImplicit false

theorem actual_compact_local_inj_neighborhood {F:ℂ→ℂ}(hF:Continuous F)
    {K:Set ℂ}(hK:IsCompact K)(hI:InjOn F K)
    (hLocal:∀z∈K,∃U:Set ℂ,IsOpen U∧z∈U∧InjOn F U):
    ∃W:Set ℂ,IsOpen W∧K⊆W∧InjOn F W:=by
  let good: Set (ℂ × ℂ):={x|F x.1=F x.2→x.1=x.2}
  have hSub:K×ˢK⊆interior good:=by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    by_cases he:x=y
    · subst y
      obtain ⟨U,hU,hxU,hIU⟩:=hLocal x hx
      exact mem_interior.2 ⟨U×ˢU,fun w hw=>fun h=>hIU hw.1 hw.2 h,hU.prod hU,hxU,hxU⟩
    · let O: Set (ℂ × ℂ):={z|F z.1≠F z.2}
      have hO:IsOpen O:=isOpen_ne_fun (hF.comp continuous_fst) (hF.comp continuous_snd)
      exact mem_interior.2 ⟨O,fun w hw h=>False.elim (hw h),hO,fun h=>he (hI hx hy h)⟩
  obtain ⟨U,V,hU,hV,hKU,hKV,hUV⟩:=generalized_tube_lemma hK hK isOpen_interior hSub
  exact ⟨U∩V,hU.inter hV,subset_inter hKU hKV,
    fun x hx y hy h=> (show (x,y)∈good from interior_subset (hUV (show (x,y)∈U×ˢV from ⟨hx.1,hy.2⟩))) h⟩

structure LocalDegree (F:ℂ→ℂ)(K L E:Set ℂ)(m:ℕ) where
  W:Set ℂ
  V:Set ℂ
  openW:IsOpen W
  boundedW:IsBounded W
  openV:IsOpen V
  coreW:K⊆W
  coreV:L⊆V
  confined:closure W∩F⁻¹'L⊆K
  degree:∀y∈V\E,{z:ℂ|z∈W∧F z=y}.ncard=m

theorem actual_pseudo_one_step_confined_degree {d p:ℕ}[NeZero p](hd:2≤d)
    {c:ℂ}{φ:ℂ≃ₜℂ}{A:Set ℂ}(T:CycleData d p c φ A)(hφ0:φ 0=0)(i:Fin p):
    let F:=criticalIter d c∘φ
    let K:=fun j:Fin p=>F^[j.val] '' A
    Nonempty (LocalDegree F (K i) (K (next i)) {c} (if i=phase 0 then d else 1)):=by
  let F:=criticalIter d c∘φ
  let K:=fun j:Fin p=>F^[j.val] '' A
  have hF:=actual_pseudo_proper_for_parts hd c φ
  have hFo:=actual_pseudo_open_for_parts hd c φ
  have hEq:F '' K i=K (next i):=T.map i
  by_cases hi:i=phase 0
  · subst i
    have hCrit:F⁻¹'K (next (phase 0))=K (phase 0):=T.criticalComplete
    obtain ⟨W,hWo,hKW,_,hWc⟩:=exists_open_between_and_isCompact_closure (T.compact (phase 0))
      isOpen_univ (subset_univ (K (phase 0)))
    let V:=(F '' Wᶜ)ᶜ
    have hVo:IsOpen V:=(hF.isClosedMap _ hWo.isClosed_compl).isOpen_compl
    have hKV:K (next (phase 0))⊆V:=by
      intro y hy
      rintro ⟨z,hz,rfl⟩
      have hZ:z∈F⁻¹'K (next (phase 0)):=hy
      rw[hCrit] at hZ
      exact hz (hKW hZ)
    refine ⟨⟨W,V,hWo,hWc.isBounded.subset subset_closure,hVo,hKW,hKV,
      (by intro z hz;change z∈K (phase 0);rw[←hCrit];exact hz.2),?_⟩⟩
    intro y hy
    have he:{z:ℂ|z∈W∧F z=y}=F⁻¹'{y}:=by
      ext z;constructor
      · exact And.right
      · intro hz
        refine ⟨?_,hz⟩
        by_contra hW
        exact hy.1 ⟨z,hW,hz⟩
    rw[he]
    simp only[ite_true]
    have he':Nat.card {z:ℂ//F z=y}=(F⁻¹'{y}).ncard:=rfl
    rw[←he']
    exact actual_pseudo_noncritical_fiber_card (by omega:0<d) c φ (fun h=>hy.2 (by simpa[h]))
  · have hZ:(0:ℂ)∈K (phase (0:ZMod p)):=by
      change (0:ℂ)∈F^[(phase (0:ZMod p)).val] '' A
      rw[GeneralMultibrot.ActualPrimitiveCycleIndex.phase_val,ZMod.val_zero,iterate_zero,image_id]
      exact T.zero
    have hLocal:∀z∈K i,∃U:Set ℂ,IsOpen U∧z∈U∧InjOn F U:=fun z hz=>
      actual_pseudo_local_injective_for_parts hd c φ hφ0 (fun he=>disjoint_left.1 (T.disjoint hi) hz (he.symm▸hZ))
    obtain ⟨O,hO,hKO,hI⟩:=actual_compact_local_inj_neighborhood hF.continuous (T.compact i) (T.regularInjective i hi) hLocal
    obtain ⟨W,hWo,hKW,hWO,hWc⟩:=exists_open_between_and_isCompact_closure (T.compact i) hO hKO
    let V:=F '' W
    have hVo:IsOpen V:=hFo _ hWo
    have hKV:K (next i)⊆V:=hEq▸image_mono hKW
    have hConf:closure W∩F⁻¹'K (next i)⊆K i:=by
      rintro z ⟨hz,hFz⟩
      have hIm:F z∈F '' K i:=hEq.symm▸hFz
      obtain ⟨w,hw,he⟩:=hIm
      exact (hI (hKO hw) (hWO hz) he)▸hw
    refine ⟨⟨W,V,hWo,hWc.isBounded.subset subset_closure,hVo,hKW,hKV,hConf,?_⟩⟩
    intro y hy
    obtain ⟨z,hz,rfl⟩:=hy.1
    have he:{w:ℂ|w∈W∧F w=F z}={z}:=by
      ext w;constructor
      · rintro ⟨hw,hEqw⟩;exact hI (hWO (subset_closure hw)) (hWO (subset_closure hz)) hEqw
      · rintro rfl;exact ⟨hz,rfl⟩
    rw[he,if_neg hi,ncard_singleton]

/-- Exact composed confined physical branches. -/
theorem actual_compose_confined_degree {F G:ℂ→ℂ}(Fc:Continuous F)(Gc:Continuous G)
    {K L M E E':Set ℂ}{m n:ℕ}(hm:0<m)(hn:0<n)
    (A:LocalDegree F K L E m)(B:LocalDegree G L M E' n)
    (hMap:MapsTo F K L):
    Nonempty (LocalDegree (G∘F) K M (E'∪G ''E) (m*n)):=by
  let W:=A.W∩F⁻¹'B.W
  have hWc:closure W⊆closure A.W∩F⁻¹'closure B.W:=by
    apply closure_minimal
    · intro z hz
      exact ⟨subset_closure hz.1,subset_closure hz.2⟩
    · exact isClosed_closure.inter (isClosed_closure.preimage Fc)
  have hConf:closure W∩(G∘F)⁻¹'M⊆K:=by
    rintro z ⟨hz,hGz⟩
    obtain ⟨hzA,hFzB⟩:=hWc hz
    have hL:F z∈L:=B.confined ⟨hFzB,hGz⟩
    exact A.confined ⟨hzA,hL⟩
  obtain ⟨V,hV,hCon⟩:=confined_local_preimage Gc B.boundedW B.confined (A.openV.mem_nhdsSet.2 A.coreV)
  obtain ⟨U,hUo,hMU,hUV⟩:=mem_nhdsSet_iff_exists.1 hV
  let V':=B.V∩U
  refine ⟨⟨W,V',A.openW.inter (B.openW.preimage Fc),A.boundedW.subset inter_subset_left,
    B.openV.inter hUo,fun z hz=>⟨A.coreW hz,B.coreW (hMap hz)⟩,subset_inter B.coreV hMU,hConf,?_⟩⟩
  intro y hy
  let J:={z:ℂ//z∈B.W∧G z=y}
  let I:ℂ→Type:=fun w=>{z:ℂ//z∈A.W∧F z=w}
  have hJ:Nat.card J=n:=by
    change Nat.card ↥{z:ℂ|z∈B.W∧G z=y}=n
    rw[Nat.card_coe_set_eq]
    exact B.degree y ⟨hy.1.1,fun hn=>hy.2 (Or.inl hn)⟩
  have hI(j:J):Nat.card (I j.val)=m:=by
    change Nat.card ↥{z:ℂ|z∈A.W∧F z=j.val}=m
    rw[Nat.card_coe_set_eq]
    refine A.degree j.val ⟨hCon _ j.2.1 (j.2.2.symm▸hUV hy.1.2),?_⟩
    intro hE
    exact hy.2 (Or.inr ⟨j.val,hE,j.2.2⟩)
  letI:Finite J:=Nat.finite_of_card_ne_zero (by rw[hJ];exact hn.ne')
  letI:Fintype J:=Fintype.ofFinite _
  letI(j:J):Finite (I j.val):=Nat.finite_of_card_ne_zero (by rw[hI j];exact hm.ne')
  let eqv:{z:ℂ//z∈W∧(G∘F) z=y}≃Σj:J,I j.val:=
    {toFun:=fun z=>⟨⟨F z,z.2.1.2,z.2.2⟩,⟨z,z.2.1.1,rfl⟩⟩
     invFun:=fun j=>⟨j.2,⟨j.2.2.1,by
       change F (j.2:ℂ)∈B.W
       rw[j.2.2.2];exact j.1.2.1⟩,by change G (F j.2)=y;rw[j.2.2.2];exact j.1.2.2⟩
     left_inv:=fun z=>Subtype.ext rfl
     right_inv:=by
       rintro ⟨⟨j,hj⟩,⟨z,hz,he⟩⟩
       change F z=j at he
       subst j
       rfl}
  change Nat.card {z:ℂ//z∈W∧(G∘F) z=y}=m*n
  rw[Nat.card_congr eqv,Nat.card_sigma]
  simp only[hI]
  rw[Finset.sum_const,Finset.card_univ,←Nat.card_eq_fintype_card,hJ]
  exact Nat.mul_comm n m

end GeneralMultibrot.ActualPrimitiveConfinedDegrees
