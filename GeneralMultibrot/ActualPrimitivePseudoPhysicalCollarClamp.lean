/- Actual physical annular compression, continuous even at wild core,
avoids the entire finite puncture set contained in physical cores.
This is an independent generic theorem for the corrected cover. -/
module
public import GeneralMultibrot.ActualPrimitiveThinCollarHomeomorph
public import GeneralMultibrot.PrimitiveActualLowSystem
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.PrimitiveActualLowSystem GeneralMultibrot.ActualPrimitiveThinCollarHomeomorph
open scoped Classical unitInterval
namespace GeneralMultibrot.ActualPrimitivePseudoPhysicalCollarClamp
set_option maxHeartbeats 3400000
set_option Elab.async false
local notation "I₀"=>unitInterval
variable {p:ℕ}{U:Set ℂ}{K:Fin p→Set ℂ}
variable {P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}
variable (H:Sys (physicalDomain U K) (physicalF U K) P h)(L:LowSystem H)
variable (i:Fin p)
local notation "e₀"=>some i

def fill (s:ℝ):Set ℂ:=K i∪P e₀ '' S s

def clampHeight (r:ℝ)(s:I₀)(y:ℝ):ℝ:=(1-(s:ℝ))*y+(s:ℝ)*min y (r/2)
lemma clampHeight_pos {r y:ℝ}(hr:0<r)(hy:0<y)(s:I₀):0<clampHeight r s y:=by
  have hm:0<min y (r/2):=lt_min hy (half_pos hr)
  rw [clampHeight]
  by_cases hs:(s:ℝ)=0
  · rw [hs];simpa using hy
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 s.property.2) hy.le) (mul_pos (lt_of_le_of_ne s.property.1 (Ne.symm hs)) hm)
lemma clampHeight_le (r:ℝ)(s:I₀)(y:ℝ):clampHeight r s y≤y:=by
  have h:=mul_le_mul_of_nonneg_left (min_le_left y (r/2)) s.property.1
  unfold clampHeight
  linarith
lemma clampHeight_zero (r y:ℝ):clampHeight r 0 y=y:=by simp [clampHeight]
lemma clampHeight_fixed {r y:ℝ}(hy:y≤r/2)(s:I₀):clampHeight r s y=y:=by rw [clampHeight,min_eq_left hy];ring
lemma clampHeight_final_lt {r y:ℝ}(hr:0<r):clampHeight r 1 y<r:=by
  simpa [clampHeight] using (min_le_right y (r/2)).trans_lt (half_lt_self hr)
lemma clampHeight_cont (r:ℝ):Continuous (fun q:I₀×ℝ=>clampHeight r q.1 q.2):=by unfold clampHeight;fun_prop

variable (r R:ℝ)(hr:0<r)(hrR:r<R)(hR:R<L.k (some i))

def clamp (s:I₀)(x:fill (K:=K) (P:=P) i R):ℂ:=
  if hx:(x:ℂ)∈K i then (x:ℂ) else
    let hz:∃z,z∈S R∧P e₀ z=(x:ℂ):=x.property.resolve_left hx
    P e₀ (radialLift (clampHeight r s) hz.choose)

include hr in
lemma clamp_lift_mem (s:I₀){z:ℂ}(hz:z∈S R):radialLift (clampHeight r s) z∈S R:=by
  change (radialLift (clampHeight r s) z).im∈Ioo 0 R
  rw [radialLift_im]
  exact ⟨clampHeight_pos hr hz.1 s,(clampHeight_le r s z.im).trans_lt hz.2⟩

include hr hR in
/-- The physical formula is independent of the chosen genuine annular
lift, by equality of the exact deck fibers. -/
lemma clamp_lift (s:I₀){x:fill (K:=K) (P:=P) i R}{z:ℂ}(hz:z∈S R)(heq:P e₀ z=(x:ℂ)):
    clamp (K:=K) (P:=P) i r R s x=P e₀ (radialLift (clampHeight r s) z):=by
  have hzH:z∈S (h e₀):=S_mono ((hR.le.trans (L.half e₀)).trans (half_le_self (H.pos e₀).le)) hz
  have hxN:(x:ℂ)∉K i:=by
    intro hK
    exact ((H.af e₀).maps hzH).2 (mem_iUnion.2 ⟨i,heq.symm ▸ hK⟩)
  unfold clamp
  rw [dif_neg hxN]
  let w:ℂ:=(x.property.resolve_left hxN).choose
  have hw:w∈S R:=(x.property.resolve_left hxN).choose_spec.1
  have hwEq:P e₀ w=(x:ℂ):=(x.property.resolve_left hxN).choose_spec.2
  change P e₀ (radialLift (clampHeight r s) w)=_
  obtain ⟨n,hn⟩:=L.fibers e₀ z (S_mono hR.le hz) w (S_mono hR.le hw) (heq.trans hwEq.symm)
  rw [hn,radialLift_deck,(H.af e₀).per
      (S_mono ((hR.le.trans (L.half e₀)).trans (half_le_self (H.pos e₀).le)) (clamp_lift_mem r R hr s hz))]

include hr hR in
lemma clamp_zero (x:fill (K:=K) (P:=P) i R):clamp (K:=K) (P:=P) i r R 0 x=x:=by
  by_cases hx:(x:ℂ)∈K i
  · exact dif_pos hx
  · obtain ⟨z,hz,heq⟩:=x.property.resolve_left hx
    rw [clamp_lift H L i r R hr hR 0 hz heq,radialLift_fixed (clampHeight_zero _ _),heq]

include hr hR in
lemma clamp_maps (s:I₀)(x:fill (K:=K) (P:=P) i R):
    clamp (K:=K) (P:=P) i r R s x∈fill (K:=K) (P:=P) i R:=by
  by_cases hx:(x:ℂ)∈K i
  · rw [clamp,dif_pos hx];exact Or.inl hx
  · obtain ⟨z,hz,heq⟩:=x.property.resolve_left hx
    rw [clamp_lift H L i r R hr hR s hz heq]
    exact Or.inr ⟨_,clamp_lift_mem r R hr s hz,rfl⟩

include hr hrR hR in
lemma clamp_final (x:fill (K:=K) (P:=P) i R):
    clamp (K:=K) (P:=P) i r R 1 x∈fill (K:=K) (P:=P) i r:=by
  by_cases hx:(x:ℂ)∈K i
  · rw [clamp,dif_pos hx];exact Or.inl hx
  · obtain ⟨z,hz,heq⟩:=x.property.resolve_left hx
    rw [clamp_lift H L i r R hr hR 1 hz heq]
    refine Or.inr ⟨radialLift (clampHeight r 1) z,?_,rfl⟩
    change (radialLift (clampHeight r 1) z).im∈Ioo 0 r
    rw [radialLift_im]
    exact ⟨clampHeight_pos hr hz.1 1,clampHeight_final_lt hr⟩

include hr hrR hR in
lemma clamp_small (s:I₀)(x:fill (K:=K) (P:=P) i R)(hx:(x:ℂ)∈fill (K:=K) (P:=P) i r):
    clamp (K:=K) (P:=P) i r R s x∈fill (K:=K) (P:=P) i r:=by
  rcases hx with hK|⟨z,hz,heq⟩
  · rw [clamp,dif_pos hK];exact Or.inl hK
  · rw [clamp_lift H L i r R hr hR s (S_mono hrR.le hz) heq]
    refine Or.inr ⟨radialLift (clampHeight r s) z,?_,rfl⟩
    change (radialLift (clampHeight r s) z).im∈Ioo 0 r
    rw [radialLift_im]
    exact ⟨clampHeight_pos hr hz.1 s,(clampHeight_le _ _ _).trans_lt hz.2⟩

include hr hR in
lemma clamp_fixed_low (s:I₀)(x:fill (K:=K) (P:=P) i R)
    (hx:(x:ℂ)∈P e₀ '' S (r/2))(hsmall:r/2≤R):
    clamp (K:=K) (P:=P) i r R s x=x:=by
  obtain ⟨z,hz,heq⟩:=hx
  rw [clamp_lift H L i r R hr hR s (S_mono hsmall hz) heq,radialLift_fixed (clampHeight_fixed hz.2.le s),heq]

include hr hrR hR in
/-- Physical compression jointly continuous, even at a wild core.
On the annular part it descends the true quotient map, and near the
core it is identically the physical input. -/
theorem actual_clamp_continuous (Ex:EndExhaustion (U:=U) (K:=K) P h):
    Continuous (fun q:I₀×fill (K:=K) (P:=P) i R=>clamp (K:=K) (P:=P) i r R q.1 q.2):=by
  let B:=fill (K:=K) (P:=P) i R
  let V:Set B:=Subtype.val ⁻¹' (P e₀ '' S R)
  have hRh:R≤h e₀:=(hR.le.trans (L.half e₀)).trans (half_le_self (H.pos e₀).le)
  have hVo:IsOpen V:=(image_open (H.af e₀) (isOpen_S _) (S_mono hRh)).preimage continuous_subtype_val
  let Q:S R→V:=fun z=>⟨⟨P e₀ z,Or.inr ⟨z,z.property,rfl⟩⟩,⟨z,z.property,rfl⟩⟩
  have hQs:Surjective Q:=by intro x;obtain ⟨z,hz,he⟩:=x.property;exact ⟨⟨z,hz⟩,Subtype.ext (Subtype.ext he)⟩
  have hQc0:Continuous (fun z:S R=>P e₀ z):=continuousOn_iff_continuous_domRestrict.1 ((H.af e₀).diff.continuousOn.mono (S_mono hRh))
  have hQc:Continuous Q:=(hQc0.subtype_mk _).subtype_mk _
  have hQo:IsOpenMap Q:=by
    intro A hA
    let W:Set ℂ:=Subtype.val '' A
    have hWo:IsOpen W:=(isOpen_S R).isOpenMap_subtype_val A hA
    have hWh:W⊆S (h e₀):=fun z hz=>by obtain ⟨v,hv,rfl⟩:=hz;exact S_mono hRh v.property
    have hEq:Q '' A=(fun x:V=>(x.val:ℂ)) ⁻¹' (P e₀ '' W):=by
      ext x
      constructor
      · rintro ⟨z,hz,rfl⟩;exact ⟨z,⟨z,hz,rfl⟩,rfl⟩
      · rintro ⟨z,⟨v,hv,rfl⟩,he⟩;exact ⟨v,hv,Subtype.ext (Subtype.ext he)⟩
    rw [hEq]
    exact (image_open (H.af e₀) hWo hWh).preimage (continuous_subtype_val.comp continuous_subtype_val)
  have hQ:IsOpenQuotientMap Q:=⟨hQs,hQc,hQo⟩
  let F:I₀×B→ℂ:=fun q=>clamp (K:=K) (P:=P) i r R q.1 q.2
  let G:I₀×V→ℂ:=fun q=>F (q.1,q.2.val)
  have hGc:Continuous G:=by
    apply (IsOpenQuotientMap.id.prodMap hQ).isQuotientMap.continuous_iff.2
    have he:G∘(Prod.map id Q)=fun q:I₀×S R=>P e₀ (radialLift (clampHeight r q.1) q.2):=by
      funext q;exact clamp_lift H L i r R hr hR q.1 q.2.property rfl
    rw [he]
    have hC:Continuous (fun q:I₀×S R=>radialLift (clampHeight r q.1) q.2):=by
      unfold radialLift;unfold clampHeight;fun_prop
    exact (H.af e₀).diff.continuousOn.comp_continuous hC
      (fun q=>S_mono hRh (clamp_lift_mem r R hr q.1 q.2.property))
  have hOn:ContinuousOn F (Prod.snd ⁻¹' V):=by
    apply continuousOn_iff_continuous_restrict.2
    let R':(Prod.snd ⁻¹' V: Set (I₀×B))→I₀×V:=fun q=>⟨q.val.1,⟨q.val.2,q.property⟩⟩
    have hR'c:Continuous R':=by unfold R';fun_prop
    exact hGc.comp hR'c
  apply continuous_iff_continuousAt.2
  intro x
  by_cases hx:x.2∈V
  · exact hOn.continuousAt ((hVo.preimage continuous_snd).mem_nhds hx)
  · have hxK:(x.2:ℂ)∈K i:=x.2.property.resolve_right hx
    obtain ⟨O,hOo,hKO,hLow⟩:=Ex.inner i (r/2) (half_pos hr)
    have hO:∀y:I₀×B,(y.2:ℂ)∈O→F y=(y.2:ℂ):=by
      intro y hy
      by_cases hyK:(y.2:ℂ)∈K i
      · exact dif_pos hyK
      · obtain ⟨z,hz,heq⟩:=y.2.property.resolve_left hyK
        have hY:(y.2:ℂ)∈physicalDomain U K:=heq ▸ (H.af e₀).maps (S_mono hRh hz)
        exact clamp_fixed_low H L i r R hr hR y.1 y.2 (hLow ⟨hy,hY⟩) ((half_lt_self hr).trans hrR).le
    have hCont:Continuous (fun q:I₀×B=>(q.2:ℂ)):=continuous_subtype_val.comp continuous_snd
    exact hCont.continuousAt.congr ((hCont.continuousAt.tendsto.eventually (hOo.mem_nhds (hKO hxK))).mono (fun y hy=>(hO y hy).symm))

include hr hR in
/-- No true puncture is crossed by this physical compression when all
punctures belong to the union of the actual invariant cores. -/
theorem actual_clamp_avoids {Z:Set ℂ}(hZ:Z⊆⋃j,K j)(s:I₀)(x:fill (K:=K) (P:=P) i R)(hx:(x:ℂ)∉Z):
    clamp (K:=K) (P:=P) i r R s x∉Z:=by
  by_cases hy:(x:ℂ)∈K i
  · rwa [clamp,dif_pos hy]
  · obtain ⟨z,hz,heq⟩:=x.property.resolve_left hy
    rw [clamp_lift H L i r R hr hR s hz heq]
    have hY:=(H.af e₀).maps (S_mono ((hR.le.trans (L.half e₀)).trans (half_le_self (H.pos e₀).le)) (clamp_lift_mem r R hr s hz))
    exact fun hz=>hY.2 (hZ hz)
end GeneralMultibrot.ActualPrimitivePseudoPhysicalCollarClamp
namespace GeneralMultibrot.ActualPrimitivePseudoPhysicalCollarClamp
set_option maxHeartbeats 2700000
set_option Elab.async false
variable {p:ℕ}{U:Set ℂ}{K:Fin p→Set ℂ}{P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}
variable (C:PhysicalHoles U K)(H:Sys (physicalDomain U K) (physicalF U K) P h)
variable (Ex:EndExhaustion (U:=U) (K:=K) P h)
variable (i:Fin p){R:ℝ}(hR:0<R)(hh:R≤h (some i))

include C H hh in
theorem fill_subset_outer:fill (K:=K) (P:=P) i R⊆U:=
  union_subset (C.sub i) (fun _ hz=>by obtain ⟨z,hz,rfl⟩:=hz;exact ((H.af (some i)).maps (S_mono hh hz)).1)

include Ex C H hR hh in
/-- The genuine low fill is open, including near an arbitrary
possibly non-locally-connected core. -/
theorem actual_fill_open:IsOpen (fill (K:=K) (P:=P) i R):=by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  rcases hx with hxK|hxP
  · obtain ⟨O,hOo,hKO,hLow⟩:=Ex.inner i R hR
    let V:=O∩(U\⋃j:{j:Fin p//j≠i},K j.val)
    have hVo:IsOpen V:=hOo.inter (C.openU.sdiff (isClosed_iUnion_of_finite fun j=>(C.compact j.val).isClosed))
    have hxV:x∈V:=by
      refine ⟨hKO hxK,C.sub i hxK,?_⟩
      intro h
      obtain ⟨j,hj⟩:=mem_iUnion.1 h
      exact disjoint_left.1 (C.disj j.val i j.property) hj hxK
    have hVsub:V⊆fill (K:=K) (P:=P) i R:=by
      intro z hz
      by_cases hki:z∈K i
      · exact Or.inl hki
      · refine Or.inr (hLow ⟨hz.1,hz.2.1,?_⟩)
        intro hK
        obtain ⟨j,hj⟩:=mem_iUnion.1 hK
        by_cases he:j=i
        · exact hki (he ▸ hj)
        · exact hz.2.2 (mem_iUnion.2 ⟨⟨j,he⟩,hj⟩)
    exact mem_of_superset (hVo.mem_nhds hxV) hVsub
  · exact mem_of_superset ((image_open (H.af (some i)) (isOpen_S _) (S_mono hh)).mem_nhds hxP) subset_union_right
end GeneralMultibrot.ActualPrimitivePseudoPhysicalCollarClamp
