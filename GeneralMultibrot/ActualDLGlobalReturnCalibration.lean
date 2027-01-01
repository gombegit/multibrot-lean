/-
Actual DL5 local-petal return vs true global obstacle-return deck
calibration. On a common physical low germ, both returned lifts
project to the same physical dynamical point. Their exact integer
difference survives the full ideal limits and is constant per
connected free slot. Distinct slots cannot collapse modulo the
actual global return degree.
-/
module
public import GeneralMultibrot.ActualDLCommonFreeSide
public import GeneralMultibrot.ActualDLNestedVerticalCut
public import GeneralMultibrot.PrimitiveAccessExhaustion

@[expose] public section
open Set Filter Topology Function Complex
open GeneralMultibrot.CanonicalQuadCore (S inv_holo)
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.ActualJordanRingHeight
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 1600000

/-- Two genuine continued paths giving the same physical projection
on a final germ determine an exact integer difference of their
finite real limits, hence one constant integer on a connected slot. -/
theorem actual_return_germ_constant_deck {S₀:Set ℝ}(hS:IsPreconnected S₀)(hSn:S₀.Nonempty)
    {p q:ℝ→ℝ}(pc:ContinuousOn p S₀)(qc:ContinuousOn q S₀)
    {P:ℂ→ℂ}{h:ℝ}(hFib:∀z∈S h,∀w∈S h,P z=P w→∃n:ℤ,w=z+n)
    {α β:ℝ→ℝ→ℂ}
    (hα:∀x∈S₀,Tendsto (α x) (𝓝[>] (0:ℝ)) (𝓝 (p x:ℂ)))
    (hβ:∀x∈S₀,Tendsto (β x) (𝓝[>] (0:ℝ)) (𝓝 (q x:ℂ)))
    (hPhys:∀x∈S₀,∀ᶠ t:ℝ in 𝓝[>] 0,α x t∈S h∧β x t∈S h∧P (α x t)=P (β x t)):
    ∃j:ℤ,∀x∈S₀,p x=q x+j:=by
  have hInt:∀x∈S₀,∃j:ℤ,p x-q x=j:=by
    intro x hx
    have hL:Tendsto (fun t=> (α x t-β x t).re) (𝓝[>] (0:ℝ)) (𝓝 (p x-q x)):=
      by simpa only [Function.comp_def,Complex.sub_re,Complex.ofReal_re] using continuous_re.continuousAt.tendsto.comp ((hα x hx).sub (hβ x hx))
    have hEv:∀ᶠ t:ℝ in 𝓝[>] 0,(α x t-β x t).re∈range ((↑):ℤ→ℝ):=by
      filter_upwards [hPhys x hx] with t ht
      obtain ⟨j,hj⟩:=hFib _ ht.2.1 _ ht.1 ht.2.2.symm
      exact ⟨j,by rw [hj,add_sub_cancel_left,Complex.intCast_re]⟩
    obtain ⟨n,hn⟩:=Real.isClosed_range_intCast.mem_of_tendsto hL hEv
    exact ⟨n,hn.symm⟩
  obtain ⟨x,hx⟩:=hSn
  obtain ⟨j,hj⟩:=hInt x hx
  refine ⟨j,fun y hy=>?_⟩
  have he:=GeneralMultibrot.PrimitiveAccessExhaustion.integer_continuous_constant hS (pc.sub qc) hInt hy hx
  change p y-q y=p x-q x at he
  rw [hj] at he
  linarith

/-- Every physical source low free-side germ really lies in the
image of the actual new-strip inclusion. This excludes global
inverse continuation assumptions outside the free side. -/
theorem actual_free_germ_in_inclusion_image {U K T:Set ℂ}
    (A:RingCoordinates U K)(R:ReflectedOrdinaryEnd A.theta A.P A.h)
    {k:ℝ}{J:ℂ→ℂ}(JImage:J '' S k=S A.h∩(A.P ⁻¹'T)ᶜ)
    {x:ℝ}(hFree:R.axisPhase x∉closure (A.theta '' (T\K))):
    ∀ᶠ z in 𝓝[S A.h] (x:ℂ),z∈J '' S k:=by
  filter_upwards [(actual_reflected_general_phase R x).eventually (isClosed_closure.isOpen_compl.mem_nhds hFree),
    self_mem_nhdsWithin] with z hz hzS
  rw [JImage]
  exact ⟨hzS,fun h=>hz (subset_closure ⟨A.P z,⟨h,(A.chart.af.maps hzS).2⟩,rfl⟩)⟩

/-- Exact global calibration of a connected local free-side slot
under the SAME physical return map F. The local target free side
may already be translated by a chosen deck; its actual physical
projection is unchanged. -/
theorem actual_global_return_slot_calibration
    {U K T V Q E:Set ℂ}
    (A:RingCoordinates U K)(B:RingCoordinates U T)(C:RingCoordinates V Q)(D:RingCoordinates V E)
    (RA:ReflectedOrdinaryEnd A.theta A.P A.h)(RC:ReflectedOrdinaryEnd C.theta C.P C.h)
    {Js Jt:ℂ→ℂ}(Jsi:InjOn Js (S B.h))(Jti:InjOn Jt (S D.h))
    (Jse:∀z∈S B.h,A.P (Js z)=B.P z)(Jte:∀z∈S D.h,C.P (Jt z)=D.P z)
    (JsIm:Js '' S B.h=S A.h∩(A.P ⁻¹'T)ᶜ)
    (JtIm:Jt '' S D.h=S C.h∩(C.P ⁻¹'E)ᶜ)
    {F L f:ℂ→ℂ}(Fm:MapsTo F (S B.h) (S D.h))
    (Fe:∀z∈S B.h,D.P (F z)=f (B.P z))
    {I₀ I₁:Set ℝ}(hI:IsPreconnected I₀)(hIN:I₀.Nonempty)
    {bs bt mu ν:ℝ→ℝ}
    (bsc:ContinuousOn bs I₀)(btc:ContinuousOn bt I₁)(muc:ContinuousOn mu I₀)(νc:Continuous ν)
    (mum:MapsTo mu I₀ I₁)
    (bsL:∀x∈I₀,Tendsto (invFunOn Js (S B.h)) (𝓝[S A.h] (x:ℂ)) (𝓝 (bs x:ℂ)))
    (btL:∀x∈I₁,Tendsto (invFunOn Jt (S D.h)) (𝓝[S C.h] (x:ℂ)) (𝓝 (bt x:ℂ)))
    (νL:∀x:ℝ,Tendsto F (𝓝[S B.h] (x:ℂ)) (𝓝 (ν x:ℂ)))
    (muL:∀x∈I₀,Tendsto L (𝓝[S A.h] (x:ℂ)) (𝓝[S C.h] (mu x:ℂ)))
    (hLocal:∀x∈I₀,∀ᶠ z in 𝓝[S A.h] (x:ℂ),C.P (L z)=f (A.P z))
    (hFreeS:∀x∈I₀,RA.axisPhase x∉closure (A.theta '' (T\K)))
    (hFreeT:∀x∈I₁,RC.axisPhase x∉closure (C.theta '' (E\Q))):
    ∃j:ℤ,∀x∈I₀,ν (bs x)=bt (mu x)+j:=by
  let Hs:=invFunOn Js (S B.h)
  let Ht:=invFunOn Jt (S D.h)
  let α:ℝ→ℝ→ℂ:=fun x t=>F (Hs (vert x t))
  let β:ℝ→ℝ→ℂ:=fun x t=>Ht (L (vert x t))
  have hSg:∀x∈I₀,∀ᶠ t:ℝ in 𝓝[>] 0,vert x t∈Js '' S B.h:=by
    intro x hx
    exact (actual_lower_strip_radial_tendsto A.chart.af.h_pos x).eventually
      (actual_free_germ_in_inclusion_image A RA JsIm (hFreeS x hx))
  have hTg:∀x∈I₀,∀ᶠ t:ℝ in 𝓝[>] 0,L (vert x t)∈Jt '' S D.h:=by
    intro x hx
    exact ((muL x hx).comp (actual_lower_strip_radial_tendsto A.chart.af.h_pos x)).eventually
      (actual_free_germ_in_inclusion_image C RC JtIm (hFreeT _ (mum hx)))
  have hα:∀x∈I₀,Tendsto (α x) (𝓝[>] (0:ℝ)) (𝓝 (ν (bs x):ℂ)):=by
    intro x hx
    apply (νL (bs x)).comp
    refine tendsto_nhdsWithin_iff.mpr ⟨(bsL x hx).comp (actual_lower_strip_radial_tendsto A.chart.af.h_pos x),?_⟩
    exact (hSg x hx).mono fun t ht=>invFunOn_mem ht
  have hβ:∀x∈I₀,Tendsto (β x) (𝓝[>] (0:ℝ)) (𝓝 (bt (mu x):ℂ)):=by
    intro x hx
    exact (btL _ (mum hx)).comp ((muL x hx).comp (actual_lower_strip_radial_tendsto A.chart.af.h_pos x))
  have hPhys:∀x∈I₀,∀ᶠ t:ℝ in 𝓝[>] (0:ℝ),α x t∈S D.h∧β x t∈S D.h∧D.P (α x t)=D.P (β x t):=by
    intro x hx
    filter_upwards [hSg x hx,hTg x hx,(actual_lower_strip_radial_tendsto A.chart.af.h_pos x).eventually
      (hLocal x hx)] with t hs ht he
    have hsM:Hs (vert x t)∈S B.h:=invFunOn_mem hs
    have htM:Ht (L (vert x t))∈S D.h:=invFunOn_mem ht
    refine ⟨Fm hsM,htM,?_⟩
    change D.P (F (Hs (vert x t)))=D.P (Ht (L (vert x t)))
    rw [Fe _ hsM,←Jse _ hsM,show Js (Hs (vert x t))=vert x t from invFunOn_eq hs,
      ←Jte _ htM,show Jt (Ht (L (vert x t)))=L (vert x t) from invFunOn_eq ht]
    simpa [vert] using he.symm
  exact actual_return_germ_constant_deck hI hIN (νc.comp_continuousOn bsc)
    (btc.comp muc mum) D.fibers hα hβ hPhys

lemma actual_real_degree_int {ν:ℝ→ℝ}{e:ℝ}(hp:∀x,ν (x+1)=ν x+e):
    ∀x:ℝ,∀n:ℤ,ν (x+n)=ν x+(n:ℝ)*e:=by
  intro x n
  induction n using Int.induction_on with
  | zero=>simp
  | succ n ih=>
    push_cast at ih⊢
    rw [show x+((n:ℝ)+1)=(x+n)+1 by ring,hp,ih]
    ring
  | pred n ih=>
    have he:=hp (x+(-n-1:ℤ))
    push_cast at he ih⊢
    rw [show x+(-(n:ℝ)-1)+1=x+ -(n:ℝ) by ring,ih] at he
    linarith

/-- Distinct free source marks in one old turn cannot produce the
same global return deck residue. This uses actual degree-one J_s
and exact finite new-to-old mark limits, not arbitrary slot
identification. -/
theorem actual_global_same_side_decks_distinct {h k:ℝ}(hk:0<k){Js:ℂ→ℂ}
    (Jsp:∀z∈S k,Js (z+1)=Js z+1)
    {ν:ℝ→ℝ}{e:ℤ}(νm:StrictMono ν)(νp:∀x,ν (x+1)=ν x+(e:ℝ))
    {x₁ x₂ a₁ a₂ y:ℝ}(hx:x₁<x₂)(hx1:x₂<x₁+1)
    (hL₁:Tendsto Js (𝓝[S k] (a₁:ℂ)) (𝓝 (x₁:ℂ)))
    (hL₂:Tendsto Js (𝓝[S k] (a₂:ℂ)) (𝓝 (x₂:ℂ)))
    {j₁ j₂:ℤ}(hC₁:ν a₁=y+j₁)(hC₂:ν a₂=y+j₂):
    ∀n:ℤ,j₁-j₂≠n*e:=by
  intro n hn
  have hnR:(j₁:ℝ)-(j₂:ℝ)=(n:ℝ)*(e:ℝ):=by exact_mod_cast hn
  have hSame:ν a₁=ν (a₂+n):=by rw [actual_real_degree_int νp,hC₁,hC₂];linarith
  have ha:a₁=a₂+n:=νm.injective hSame
  have hL₂':Tendsto (fun t:ℝ=>Js (vert a₂ t)) (𝓝[>] (0:ℝ)) (𝓝 (x₂:ℂ)):=
    hL₂.comp (actual_lower_strip_radial_tendsto hk a₂)
  have hL₁':Tendsto (fun t:ℝ=>Js (vert a₁ t)) (𝓝[>] (0:ℝ)) (𝓝 (x₁:ℂ)):=
    hL₁.comp (actual_lower_strip_radial_tendsto hk a₁)
  have hL:Tendsto (fun t:ℝ=>Js (vert a₁ t)) (𝓝[>] (0:ℝ)) (𝓝 ((x₂:ℂ)+n)):=by
    refine (hL₂'.add_const (n:ℂ)).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hk] with t ht
    have he:=actual_nested_lift_period_int Jsp (vert a₂ t) (vert_mem ht) n
    have hh:vert a₁ t=vert a₂ t+n:=by rw [ha];simp [vert];ring
    rw [hh]
    exact he.symm
  have hxE:((x₁:ℂ))=(x₂:ℂ)+n:=tendsto_nhds_unique hL₁' hL
  have hxR:x₁=x₂+(n:ℝ):=by simpa using congrArg Complex.re hxE
  have hn0:(n:ℝ)<0:=by linarith
  have hn1:(-1:ℝ)<(n:ℝ):=by linarith
  have hn0':n<0:=by exact_mod_cast hn0
  have hn1':-1<n:=by exact_mod_cast hn1
  omega

end GeneralMultibrot.ActualDLRealAttachment
