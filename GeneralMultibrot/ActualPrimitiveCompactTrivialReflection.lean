/- No hidden nontrivial-class premise in the physical HArc selection.
A compact Kahn trivial collapse restricted to any time strictly below
the terminal collapse is a genuinely proper open homotopy. Compact
avoidance follows by uniform compactness of the full terminal square.
Reflection through a true bounded raw trim does not assume that
inclusion of the original exterior into the full plane is proper. -/
module
public import GeneralMultibrot.ActualPrimitiveCompactKahnClass
public import GeneralMultibrot.ActualPrimitiveCompactProperOpenGeneral
public import GeneralMultibrot.ActualPrimitiveRawMarkedClassIff
@[expose] public section
noncomputable section
open Set Function Topology Metric unitInterval
open GeneralMultibrot.RouteArcCount GeneralMultibrot.PrimitiveKahnSource
open GeneralMultibrot.ActualPrimitiveRadialTailRecovery
open GeneralMultibrot.ActualPrimitiveSpliceHomotopyRecovery
open GeneralMultibrot.ActualPrimitiveCompactKahnClass
open GeneralMultibrot.ActualPrimitiveCompactProperOpenGeneral
open GeneralMultibrot.ActualPrimitiveBoundedClassRecovery
open GeneralMultibrot.ActualPrimitiveUniformPhysicalShell
open GeneralMultibrot.ActualPrimitiveTrimClassReflection
open GeneralMultibrot.ActualPrimitiveRawMarkedClassIff
open GeneralMultibrot.ActualPrimitivePHomJoinRecovery
open GeneralMultibrot.ActualPrimitiveDetouredTowerClass (phom_map_homeo)
namespace GeneralMultibrot.ActualPrimitiveCompactTrivialReflection
set_option maxHeartbeats 3500000
variable {ι:Type*}(E:ι→ℂ≃ₜℂ)
theorem actual_compact_trivial_ptriv (a:C(I₀,ℂ))(ha:Proper (⋃i,disk E i) a)
    (hT:Trivial (⋃i,disk E i) a):PTriv (actualGap E a ha):=by
  intro C hC
  obtain ⟨H,h0,hPr,h1⟩:=hT
  let D:Set ℂ:=Subtype.val ''C
  have hD:IsClosed D:=(hC.image continuous_subtype_val).isClosed
  let Q:Set I₀:=Prod.fst ''(H ⁻¹' D)
  have hQ:IsCompact Q:=((hD.preimage H.continuous).isCompact).image continuous_fst
  have hN:(1:I₀)∉Q:=by
    rintro ⟨⟨s,t⟩,hs,he⟩
    change s=1 at he
    subst s
    obtain ⟨x,hx,hEq⟩:=hs
    exact x.property (hEq.symm ▸ h1 t)
  obtain ⟨δ,hδ,hδB⟩:=Metric.mem_nhds_iff.1 (hQ.isClosed.isOpen_compl.mem_nhds hN)
  let ε:ℝ:=min δ 1/2
  have hε:0<ε:=half_pos (lt_min hδ one_pos)
  have hε₁:ε≤1/2:=by dsimp [ε];exact div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  let s:I₀:=⟨1-ε,by linarith,by linarith⟩
  have hs:s≠1:=fun h=>by have he:=congrArg Subtype.val h;change 1-ε=1 at he;linarith
  have hsQ:s∉Q:=hδB (by change dist (1-ε) (1:ℝ)<δ;rw [Real.dist_eq,show 1-ε-1 = -ε by ring,abs_neg,abs_of_pos hε];dsimp [ε];linarith [min_le_left δ 1])
  let reparam:I₀→I₀:=fun u=>⟨(s:ℝ)*(u:ℝ),mul_nonneg s.property.1 u.property.1,
    (mul_le_mul_of_nonneg_left u.property.2 s.property.1).trans (by simpa using s.property.2)⟩
  have hrc:Continuous reparam:=by unfold reparam;fun_prop
  have hr0:reparam 0=0:=Subtype.ext (by simp [reparam])
  have hr1:reparam 1=s:=Subtype.ext (by simp [reparam])
  have hrne(u:I₀):reparam u≠1:=fun h=>by
    have he:=congrArg Subtype.val h
    change (s:ℝ)*(u:ℝ)=1 at he
    have hle: (s:ℝ)*(u:ℝ)≤s:=(mul_le_mul_of_nonneg_left u.property.2 s.property.1).trans_eq (mul_one _)
    have hm:(s:ℝ)<1:=lt_of_le_of_ne s.property.2 (fun he=>hs (Subtype.ext he))
    linarith
  let H':C(I₀×I₀,ℂ):=⟨fun q=>H (reparam q.1,q.2),H.continuous.comp ((hrc.comp continuous_fst).prodMk continuous_snd)⟩
  have hPr':∀u,Proper (⋃i,disk E i) (H'.curry u):=fun u=>hPr _ (hrne u)
  let G:=openFamily H' hPr'
  let b:J→ext E:=fun t=>G (1,t)
  refine ⟨b,⟨G,actual_compact_family_proper H' hPr',?_,fun _=>rfl⟩,?_⟩
  · intro t;apply Subtype.ext
    change H (reparam 0,GeneralMultibrot.ActualPrimitiveCompactSpliceRecovery.clos t)=a _
    rw [hr0,h0]
  · intro t ht
    apply hsQ
    refine ⟨(s,GeneralMultibrot.ActualPrimitiveCompactSpliceRecovery.clos t),?_,rfl⟩
    exact ⟨b t,ht,by change H (reparam 1,_) = H (s,_);rw [hr1]⟩

theorem ptriv_congr {Y:Type}[TopologicalSpace Y][T2Space Y][CompactlyCoherentSpace Y]
    {a b:J→Y}(h:PHom a b)(hb:PTriv b):PTriv a:=by
  intro C hC
  obtain ⟨x,hX,hA⟩:=hb C hC
  exact ⟨x,phom_trans h hX,hA⟩
theorem ptriv_push {X Y:Type}[TopologicalSpace X][TopologicalSpace Y]
    (E:X≃ₜY){a:J→X}(ha:PTriv a):PTriv (E∘a):=by
  intro C hC
  obtain ⟨b,hB,hAvoid⟩:=ha (E.symm '' C) (hC.image E.symm.continuous)
  exact ⟨E∘b,phom_map_homeo E hB,fun t ht=>hAvoid t ⟨E (b t),ht,E.symm_apply_apply _⟩⟩

section
variable {K:Set ℂ}(O:ℂ≃ₜℂ)(r:ℝ)(hr:0<r)(hr₁:r<1)
variable (hCore:K⊆O ''ball 0 r)(a:J→Y O (K:=K))
variable (ha:∀t:J,‖O.symm (a t:ℂ)‖<r)
include hr hr₁ hCore ha in
theorem actual_bounded_ptriv_reflection (hT:PTriv (fullIncl O∘a)):PTriv a:=by
  intro C hC
  let S:=shell (X:=Kᶜ) O r
  let D: Set ↥(Kᶜ):=fullIncl O '' C∪S
  have hS:O ''sphere 0 r⊆Kᶜ:=shell_outside O r hCore
  have hi:Continuous (fullIncl (K:=K) O):=continuous_subtype_val.subtype_mk _
  have hD:IsCompact D:=(hC.image hi).union (shell_compact O r hS)
  obtain ⟨b,hB,hAvoid⟩:=hT D hD
  obtain ⟨H,hH,h0,h1⟩:=hB
  obtain ⟨δ,hδ,hLow⟩:=actual_uniform_shell_low O r hS H hH
    ⟨1,one_pos,fun t _=>by rw [h0];exact ha t⟩
  have hb(t:J):‖O.symm (b t:ℂ)‖<r:=by
    have hc:Continuous b:=(hH.continuous.comp (continuous_const.prodMk continuous_id)).congr (fun t=>h1 t)
    let f:J→ℝ:=fun t=>‖O.symm (b t:ℂ)‖
    have hf:Continuous f:=(O.symm.continuous.comp (continuous_subtype_val.comp hc)).norm
    let t₀:J:=⟨min δ 1/2,half_pos (lt_min hδ one_pos),by linarith [min_le_right δ 1]⟩
    have ht₀:(t₀:ℝ)<δ:=by change min δ 1/2<δ;linarith [min_le_left δ 1]
    have h0':f t₀<r:=by change ‖O.symm (b t₀:ℂ)‖<r;rw [←h1];exact hLow 1 t₀ ht₀
    by_contra! hn
    letI:PreconnectedSpace J:=isPreconnected_iff_preconnectedSpace.1 isPreconnected_Ioo
    have hOrd:OrdConnected (range f):=(isPreconnected_range hf).ordConnected
    obtain ⟨v,hv⟩:=hOrd.out ⟨t₀,rfl⟩ ⟨t,rfl⟩ ⟨h0'.le,hn⟩
    exact hAvoid v (Or.inr hv)
  have hRef:=actual_bounded_class_reflection O r hr hCore hr₁ (fullIncl O∘a) b ⟨H,hH,h0,h1⟩ ha hb
  have he:inY O r hr₁ (fullIncl O∘a) ha=a:=by funext t;apply Subtype.ext;rfl
  rw [he] at hRef
  refine ⟨inY O r hr₁ b hb,hRef,fun t ht=>hAvoid t (Or.inl ?_)⟩
  exact ⟨inY O r hr₁ b hb t,ht,Subtype.ext rfl⟩
end

section
variable {K X:Set ℂ}(O:ℂ≃ₜℂ)(r:ℝ)(hr:0<r)(hr₁:r<1)(hCore:K⊆O ''ball 0 r)
variable (T:↥(Y O (K:=K))≃ₜX)(B:ι→ℝ)(M:↥(Kᶜ)≃ₜext E)(hX:X⊆Y O (K:=K))
variable {i j:ι}{A₀ A₁:ℂ≃ₜℂ}{r₀ r₁:ℝ}
variable (u:RawData O r T E B M hX i j A₀ A₁ r₀ r₁)
variable (a:C(I₀,ℂ))(ha:Proper (⋃i,disk E i) a)
variable (hComp:PHom (markPath O E M u.canonical.path) (actualGap E a ha))
include hr hr₁ hCore hComp in
theorem actual_compact_trivial_forces_raw_trivial(h:Trivial (⋃i,disk E i) a):PTriv u.path:=by
  have hc:PTriv (markPath O E M u.canonical.path):=ptriv_congr hComp (actual_compact_trivial_ptriv E a ha h)
  have hFull:=ptriv_push M.symm hc
  have he:M.symm∘markPath O E M u.canonical.path=fullIncl O∘u.canonical.path:=by
    funext t;exact M.symm_apply_apply (fullIncl O (u.canonical.path t))
  rw [he] at hFull
  have hB:=actual_bounded_ptriv_reflection O r hr hr₁ hCore u.canonical.path u.canonical.rangeSmall hFull
  exact ptriv_congr (phom_symm u.trimClass) (ptriv_push T hB)
end
end GeneralMultibrot.ActualPrimitiveCompactTrivialReflection
#print axioms GeneralMultibrot.ActualPrimitiveCompactTrivialReflection.actual_compact_trivial_forces_raw_trivial
