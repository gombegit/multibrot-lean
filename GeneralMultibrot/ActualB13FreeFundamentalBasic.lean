/- Fundamental groups of actual convex regions and once-punctured
convex regions are free; the once-punctured case uses the already
proved rank≤1 theorem and the genuine winding of a small circle.
The full van Kampen theorem combines two free factors across a
simply connected overlap. -/
module
public import GeneralMultibrot.ActualB13FiniteLandedFamilyMaps
public import GeneralMultibrot.TauCeti.AlgebraicTopology.FundamentalGroup.Homeomorph
public import GeneralMultibrot.TauCeti.AlgebraicTopology.FundamentalGroup.VanKampen.Basic
public import Mathlib.GroupTheory.FreeGroup.NielsenSchreier
public import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
public import Mathlib.GroupTheory.Coprod.Basic
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex CategoryTheory
open GeneralMultibrot.CanonicalWinding GeneralMultibrot.ActualB13LandedPathClass
open GeneralMultibrot.RouteOrder GeneralMultibrot.RoutePunct
open scoped Real Monoid.Coprod
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 3200000

theorem actual_free_of_injective_map {G H:Type*}[Group G][Group H][IsFreeGroup H]
    (f:G→*H)(hf:Injective f):IsFreeGroup G:=
  IsFreeGroup.ofMulEquiv (MonoidHom.ofInjective hf).symm

theorem actual_free_pi1_convex {C:Set ℂ}(hC:Convex ℝ C)(p:C):
    IsFreeGroup (FundamentalGroup C p):=by
  have hGen:=gen_convex hC ⟨p,p.2⟩
  obtain ⟨a,ha⟩:=actual_rank_bound_indexed_generators hGen p
  have hRange:range a=∅:=by
    ext z
    constructor
    · rintro ⟨i,hi⟩;exact Fin.elim0 i
    · intro h;exact h.elim
  rw[hRange,Subgroup.closure_empty] at ha
  have hSub:Subsingleton (FundamentalGroup C p):=⟨fun x y=>by
    have hx:x∈(⊥:Subgroup (FundamentalGroup C p)):=ha.symm ▸ Subgroup.mem_top x
    have hy:y∈(⊥:Subgroup (FundamentalGroup C p)):=ha.symm ▸ Subgroup.mem_top y
    exact (Subgroup.mem_bot.1 hx).trans (Subgroup.mem_bot.1 hy).symm⟩
  exact actual_free_of_injective_map (1:FundamentalGroup C p→*FreeGroup Unit)
    (fun _ _ _=>Subsingleton.elim _ _)

/-- The actual cyclic generator of a once punctured convex
region is detected by the signed winding of a genuine small
physical circle; the fundamental group embeds in Z. -/
theorem actual_free_pi1_convex_puncture {C:Set ℂ}(hC:Convex ℝ C)(hO:IsOpen C)
    {a:ℂ}(ha:a∈C)(p:↥(C\{a})):IsFreeGroup (FundamentalGroup ↥(C\{a}) p):=by
  let O:=C\{a}
  have hGen:=gen_punct hC hO ha
  letI:PathConnectedSpace O:=hGen.1
  obtain ⟨r,hr,hBall⟩:=Metric.isOpen_iff.1 hO a ha
  let b:=a+((r/2:ℝ):ℂ)
  have hb0:b≠a:=by
    intro e
    have h:=congrArg Complex.re e
    dsimp[b] at h
    simp at h
    linarith
  have hbB:b∈ball a r:=by
    rw[mem_ball,dist_eq_norm,show b-a=((r/2:ℝ):ℂ) by dsimp[b];ring,norm_real,Real.norm_of_nonneg (half_pos hr).le]
    linarith
  have hb: b∈O:=⟨hBall hbB,fun he=>hb0 (mem_singleton_iff.1 he)⟩
  let p₀:O:=⟨b,hb⟩
  let G:=FundamentalGroup O p₀
  have haOff:a∉O:=fun h=>h.2 (mem_singleton a)
  let W:=actualFundamentalWindHom p₀ haOff
  have hbB':b∈ball a r\{a}:=⟨hbB,fun he=>hb0 (mem_singleton_iff.1 he)⟩
  obtain ⟨L,hL⟩:=actual_unit_meridian_path hbB'
  have L':FullPath O b b (unitMeridian a b):=
    ⟨L.1,fun t ht=>⟨hBall (L.2.1 ht).1,(L.2.1 ht).2⟩,L.2.2⟩
  let z:G:=FundamentalGroup.fromPath
    (Path.Homotopic.Quotient.mk (fullPathSubtype L' hb hb))
  have hz:Multiplicative.toAdd (W z)=1:=by
    have hh:=actualFundamentalWindHom_fullPath hb haOff L'
    rw[hL] at hh
    exact_mod_cast hh
  obtain ⟨s,hs⟩:=actual_rank_bound_indexed_generators hGen p₀
  let u:G:=s 0
  have hRange:range s={u}:=by
    ext t
    constructor
    · rintro ⟨i,rfl⟩
      rw[show i=0 by exact Subsingleton.elim _ _]
      exact mem_singleton _
    · intro h
      exact ⟨0,(mem_singleton_iff.1 h).symm⟩
  rw[hRange] at hs
  have hPow(t:G):∃k:ℤ,u^k=t:=Subgroup.mem_closure_singleton.1
    (hs.symm ▸ Subgroup.mem_top t)
  have hNu:Multiplicative.toAdd (W u)≠0:=by
    intro e
    obtain ⟨k,hk⟩:=hPow z
    have h:=congrArg (fun x=>Multiplicative.toAdd (W x)) hk
    rw[map_zpow W,toAdd_zpow,e,zsmul_zero,hz] at h
    exact zero_ne_one h
  have hIn:Injective W:=by
    intro x y he
    obtain ⟨k,rfl⟩:=hPow x
    obtain ⟨l,rfl⟩:=hPow y
    have h:=congrArg Multiplicative.toAdd he
    rw[map_zpow W,map_zpow W,toAdd_zpow,toAdd_zpow,
      zsmul_eq_mul,zsmul_eq_mul] at h
    have e:k=l:=mul_right_cancel₀ hNu h
    rw[e]
  haveI:IsFreeGroup (Multiplicative ℤ):=
    IsFreeGroup.ofMulEquiv (FreeGroup.mulEquivIntOfUnique (α:=Unit))
  haveI:IsFreeGroup G:=actual_free_of_injective_map W hIn
  exact IsFreeGroup.ofMulEquiv (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected p₀ p)

/-- Binary free product: the union of the two actual free
bases is a free basis, directly by the universal properties. -/
theorem actual_free_binary_coprod {G H:Type*}[Group G][Group H][IsFreeGroup G][IsFreeGroup H]:
    IsFreeGroup (G ∗ H):=by
  let A:=IsFreeGroup.Generators G
  let B:=IsFreeGroup.Generators H
  let a:=IsFreeGroup.basis G
  let b:=IsFreeGroup.basis H
  let of: A⊕B→G∗H:=Sum.elim (Monoid.Coprod.inl∘a) (Monoid.Coprod.inr∘b)
  apply IsFreeGroup.ofUniqueLift (A⊕B) of
  intro K _ f
  let u:G→*K := a.lift (fun i=>f (Sum.inl i))
  let v:H→*K := b.lift (fun i=>f (Sum.inr i))
  refine ⟨Monoid.Coprod.lift u v,?_,?_⟩
  · intro i
    cases i <;> simp[of,u,v]
  · intro h hh
    apply Monoid.Coprod.hom_ext
    · apply a.ext_hom
      intro i
      simpa[of,u] using hh (Sum.inl i)
    · apply b.ext_hom
      intro i
      simpa[of,v] using hh (Sum.inr i)

/-- Full van Kampen gluing across a simply connected overlap,
transporting the true physical subspace factors. -/
theorem actual_free_pi1_union {A B:Set ℂ}(hAo:IsOpen A)(hBo:IsOpen B)
    (hA:IsPathConnected A)(hB:IsPathConnected B)(hAB:IsSimplyConnected (A∩B))
    (hFreeA:∀p:A,IsFreeGroup (FundamentalGroup A p))
    (hFreeB:∀p:B,IsFreeGroup (FundamentalGroup B p))
    (p:↥(A∪B)):IsFreeGroup (FundamentalGroup ↥(A∪B) p):=by
  let X:=↥(A∪B)
  let A':Set X:=Subtype.val ⁻¹' A
  let B':Set X:=Subtype.val ⁻¹' B
  obtain ⟨x,hxA,hxB⟩:=hAB.isPathConnected.nonempty
  let x':X:=⟨x,Or.inl hxA⟩
  let eA:A'≃ₜA:=Topology.IsEmbedding.subtypeVal.homeomorphOfSubsetRange
    (fun z hz=>⟨⟨z,Or.inl hz⟩,rfl⟩)
  let eB:B'≃ₜB:=Topology.IsEmbedding.subtypeVal.homeomorphOfSubsetRange
    (fun z hz=>⟨⟨z,Or.inr hz⟩,rfl⟩)
  let eAB:↥(A'∩B')≃ₜ↥(A∩B):=Topology.IsEmbedding.subtypeVal.homeomorphOfSubsetRange
    (s:=A∩B) (fun z hz=>⟨(⟨z,Or.inl hz.1⟩:X),rfl⟩)
  have hA':IsPathConnected A':=hA.preimage_coe subset_union_left
  have hB':IsPathConnected B':=hB.preimage_coe subset_union_right
  have hAB':IsSimplyConnected (A'∩B'):=eAB.toHomotopyEquiv.simplyConnectedSpace_iff.mpr hAB
  have hCover:interior A'∪interior B'=univ:=by
    rw[(hAo.preimage continuous_subtype_val).interior_eq,
      (hBo.preimage continuous_subtype_val).interior_eq]
    ext z
    exact iff_of_true z.2 (mem_univ z)
  let pA:A':=⟨x',hxA⟩
  let pB:B':=⟨x',hxB⟩
  haveI:IsFreeGroup (FundamentalGroup A (eA pA)):=hFreeA _
  haveI:IsFreeGroup (FundamentalGroup B (eB pB)):=hFreeB _
  haveI:IsFreeGroup (FundamentalGroup A' pA):=
    IsFreeGroup.ofMulEquiv (FundamentalGroup.homeomorphMulEquivOfEq eA (rfl:eA pA=eA pA)).symm
  haveI:IsFreeGroup (FundamentalGroup B' pB):=
    IsFreeGroup.ofMulEquiv (FundamentalGroup.homeomorphMulEquivOfEq eB (rfl:eB pB=eB pB)).symm
  haveI:IsFreeGroup (FundamentalGroup A' pA∗FundamentalGroup B' pB):=actual_free_binary_coprod
  haveI:IsFreeGroup (FundamentalGroup X x'):=
    IsFreeGroup.ofMulEquiv (TauCeti.vanKampenEquiv hCover hA' hB' hAB' hxA hxB)
  haveI:PathConnectedSpace X:=isPathConnected_iff_pathConnectedSpace.1
    (hA.union hB ⟨x,hxA,hxB⟩)
  exact IsFreeGroup.ofMulEquiv (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected x' p)

end GeneralMultibrot.ActualNormalizedFilledEnd
