/- Actual prepared phase marks and genuine collar-only compression of their physical fills. -/
module
public import GeneralMultibrot.ActualPrimitivePreparedChain
public import GeneralMultibrot.ActualPrimitiveThinCollarHomeomorph
public import GeneralMultibrot.ActualPrimitivePhysicalGapPaths
@[expose] public section
section
/- Verbatim originally uncompiled ActualPrimitivePreparedFineFill SHA256 bc990fbe58e500343fb39b54f726c9f598ca59e36849fe9dce18b3ce9f21f09e. -/
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.PrimitiveActualMarkedTower
open GeneralMultibrot.PrimitivePhysicalCyclicScale GeneralMultibrot.PrimitiveActualLowSystem
open GeneralMultibrot.ActualPrimitiveThinCollarHomeomorph GeneralMultibrot.ActualPrimitiveCanonicalContours
open GeneralMultibrot.ActualPrimitivePreparedSource GeneralMultibrot.PrimitiveQuantitative
namespace GeneralMultibrot.ActualPrimitivePreparedFineFill
set_option maxHeartbeats 3600000
set_option Elab.async false
variable {d p τ:ℕ}[NeZero p]{c:ℂ}
variable {hd:2≤d}{U:Set ℂ}{K:Fin p→Set ℂ}{C:PhysicalHoles U K}
variable {P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}{H:Sys (physicalDomain U K) (physicalF U K) P h}
variable {m:ℕ}{a:Fin m→Arc P h}{D:MeasuredCanonicalFamily H a}
variable {w Wout Cerr:ℝ}{A:Arcs p 1 w Wout Cerr}{b:A.Arc→Arc P h}
variable {hneq:∀α β,α≠β→¬(b α).Eqv (b β)}
variable (Q:Prepared (τ:=τ) (c:=c) hd C H D A b hneq)

/-- Every true low-height point below the prepared marked contour
belongs to its corresponding open phase mark. This follows from
connectedness, actual end-neighborhood convergence, and the precise
physical contour equation, not from label convention. -/
theorem actual_prepared_low_inside (i:ZMod p):
    P (some (phase i)) '' S (Q.r (some (phase i))) ⊆Q.M.B i:=by
  let e:Option (Fin p):=some (phase i)
  let r:=Q.r e
  have hr:0<r:=Q.hrPos _
  have hrk:r<Q.L.k e:=(Q.hr e).2.trans (half_lt_self (Q.L.pos e))
  have hrh:r<h e:=hrk.trans ((Q.L.half e).trans_lt (half_lt_self (H.pos e)))
  have hDis:Disjoint (P e '' S r) (frontier (Q.M.B i)):=by
    rw [Q.hFr i]
    apply disjoint_left.2
    rintro x ⟨z,hz,rfl⟩ ⟨t,ht,hEq⟩
    let v:ℂ:=(t:ℂ)+(r:ℂ)*I
    have hv:v∈S (Q.L.k e):=by change v.im∈Ioo 0 (Q.L.k e);simpa [v] using And.intro hr hrk
    have hze:z∈S (Q.L.k e):=S_mono hrk.le hz
    obtain ⟨n,hn⟩:=Q.L.fibers e z hze v hv hEq.symm
    have he:r=z.im:=by simpa [v] using congrArg Complex.im hn
    exact hz.2.ne he.symm
  have hB:Q.M.B i∈physicalF U K e:=by
    change Q.M.B i∈𝓝ˢ (K (phase i))
    exact (Q.M.Bopen i).mem_nhdsSet.mpr (by rw [←Q.fineCore i];exact Q.M.Ksub i)
  obtain ⟨δ,hδ,hLow⟩:=(H.af e).low (Q.M.B i) hB
  let z:ℂ:=(min δ r/2:ℝ)*I
  have hz:z∈S r:=by
    change z.im∈Ioo 0 r
    have hIm:z.im=min δ r/2:=by simp [z]
    rw [hIm]
    exact ⟨half_pos (lt_min hδ hr),(half_lt_self (lt_min hδ hr)).trans_le (min_le_right _ _)⟩
  have hzδ:z.im<δ:=by simpa [z] using (half_lt_self (lt_min hδ hr)).trans_le (min_le_left δ r)
  have hHit:(P e '' S r∩Q.M.B i).Nonempty:=
    ⟨P e z,mem_image_of_mem _ hz,hLow z (S_mono hrh.le hz) hzδ⟩
  exact ((GeneralMultibrot.CanonicalStripAutomorphism.convex_S r).isPreconnected.image _ ((H.af e).diff.continuousOn.mono (S_mono hrh.le))).subset_of_disjoint_frontier hDis hHit

theorem actual_prepared_height_line (i:ZMod p){z:ℂ}
    (hz:z.im=Q.r (some (phase i))):P (some (phase i)) z∈frontier (Q.M.B i):=by
  rw [Q.hFr i]
  let e:Option (Fin p):=some (phase i)
  have hHeight:0<Q.r e:=Q.hrPos _
  have hHalf:Q.r e<h e:=((Q.hr e).2.trans (half_lt_self (Q.L.pos e))).trans
    ((Q.L.half e).trans_lt (half_lt_self (H.pos e)))
  have hRep:z=(z.re:ℂ)+(Q.r e:ℂ)*I:=by rw [←hz];exact (Complex.re_add_im z).symm
  have hW:=(actual_low_circle_real_param H e hHeight hHalf).2 z.re
  change P e ((z.re:ℂ)+(Q.r e:ℂ)*I)∈_ at hW
  rwa [←hRep] at hW

/-- The prepared actual marks are exactly these low collar fills,
using the complementary equality of the literal trimmed domain. -/
theorem actual_prepared_fine_fill (i:ZMod p):
    Q.M.B i=K (phase i)∪P (some (phase i)) '' S (Q.r (some (phase i))) :=by
  refine subset_antisymm ?_ (union_subset (by rw [←Q.fineCore i];exact Q.M.Ksub i) (actual_prepared_low_inside Q i))
  intro x hx
  by_contra hn
  have hxU:x∈U:=Q.O.inside i hx
  have hxY:x∈physicalDomain U K:=by
    refine ⟨hxU,?_⟩
    intro hK
    obtain ⟨j,hj⟩:=mem_iUnion.1 hK
    let k:=ZMod.finEquiv p j
    have hk:phase k=j:=by simp [k,phase]
    have hxk:x∈Q.M.B k:=Q.M.Ksub k (by rw [Q.fineCore k,hk];exact hj)
    by_cases he:k=i
    · exact hn (Or.inl (by rwa [←he,hk]))
    · exact disjoint_left.1 (Q.fineDisj he) (subset_closure hxk) (subset_closure hx)
  have hxT:x∈trimmed H Q.L Q.r:=by
    refine ⟨hxY,?_⟩
    intro e z hz heq
    cases e with
    | none=>rw [Q.hrZero];exact hz.1
    | some j=>
      by_contra! hh
      let k:=ZMod.finEquiv p j
      have hk:phase k=j:=by simp [k,phase]
      have hxcl:x∈closure (Q.M.B k):=by
        rcases lt_or_eq_of_le hh with hlt|he
        · apply subset_closure
          apply actual_prepared_low_inside Q k
          rw [hk]
          exact ⟨z,⟨hz.1,hlt⟩,heq⟩
        · apply frontier_subset_closure
          rw [←heq]
          simpa only [hk] using (actual_prepared_height_line Q k (z:=z) (by rwa [hk]))
      have hki:k=i:=by
        by_contra hne
        exact disjoint_left.1 (Q.fineDisj hne) hxcl (subset_closure hx)
      have hji:j=phase i:=by rw [←hk,hki]
      rw [hji] at hh heq
      rcases lt_or_eq_of_le hh with hlt|he
      · exact hn (Or.inr ⟨z,⟨hz.1,hlt⟩,heq⟩)
      · have hF:x∈frontier (Q.M.B i):=heq ▸ actual_prepared_height_line Q i he
        exact hF.2 ((Q.M.Bopen i).interior_eq.symm ▸ hx)
  rw [Q.hV] at hxT
  exact hxT.2 (mem_iUnion.2 ⟨i,subset_closure hx⟩)
end GeneralMultibrot.ActualPrimitivePreparedFineFill
end

section
/- Verbatim originally uncompiled ActualPrimitivePhysicalCollarClamp SHA256 78cf4258261849a23131e062328ce3262e3d927593392f4fd2530165bb331725. -/
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.PrimitiveActualLowSystem GeneralMultibrot.ActualPrimitiveThinCollarHomeomorph
open scoped Classical unitInterval
namespace GeneralMultibrot.ActualPrimitivePhysicalCollarClamp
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
end GeneralMultibrot.ActualPrimitivePhysicalCollarClamp
end

#check GeneralMultibrot.ActualPrimitivePreparedFineFill.actual_prepared_fine_fill
#check GeneralMultibrot.ActualPrimitivePhysicalCollarClamp.actual_clamp_continuous
#check GeneralMultibrot.ActualPrimitivePhysicalCollarClamp.actual_clamp_avoids
