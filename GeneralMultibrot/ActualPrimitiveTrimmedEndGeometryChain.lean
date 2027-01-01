/- Consolidated unbuilt actual finite trimmed-end geometry drafts. All
original namespaces retained; the original source and SHA256 archived.
No weakening of physical endpoint or proper-class hypotheses. -/
module
public import GeneralMultibrot.ActualPrimitiveTrimmedTargetClasses
public import GeneralMultibrot.ActualPrimitiveProjectedNontrivial
public import GeneralMultibrot.PrimitiveActualLowSystem
public import GeneralMultibrot.CanonicalActualGapMetric
public import GeneralMultibrot.CanonicalIntrinsicWidth
public import GeneralMultibrot.PrimitiveQuantitative
public import GeneralMultibrot.CanonicalAreaF
public import GeneralMultibrot.CanonicalActualSelectedGapIntervals
@[expose] public section
noncomputable section

/- Exact actual source-to-target marking through a finite physical
trim. At a positive contour endpoint the explicit inverse collar
homeomorphism takes the approaching thin path to a genuine low tail
of the SAME original canonical end; at a zero trim the corresponding
low end is unchanged. Hence projected nontrivial source classes can
be compared to the ORIGINAL finite canonical family. -/
section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.PrimitiveActualLowSystem GeneralMultibrot.ActualPrimitiveThinCollarHomeomorph
open GeneralMultibrot.PrimitiveProperHomotopyTails GeneralMultibrot.PrimitiveCanonicalProperClass
open GeneralMultibrot.ActualPrimitiveMarkProperPath GeneralMultibrot.RouteArcCount
namespace GeneralMultibrot.ActualPrimitiveTrimmedMarking
set_option maxHeartbeats 3500000

variable {ι:Type}[Fintype ι]{Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    (H:Sys Y N P h)(L:LowSystem H)(a:ι→ℝ)(ha:∀e,0≤a e∧a e<L.k e/2)

include ha in
lemma pull_maps (e:ι):MapsTo (radialPull (a e) (L.k e/2)) (Ioo (a e) (L.k e)) (Ioo 0 (L.k e)):=by
  intro t ht
  let r:=L.k e/2
  have hr:0<r:=half_pos (L.pos e)
  have hu:a e<r:=(ha e).2
  rcases le_or_gt t r with htr|htr
  · change radialPull (a e) r t∈Ioo 0 (L.k e)
    rw [radialPull_low hu htr]
    have hp:0<r/(r-a e):=div_pos hr (sub_pos.2 hu)
    have hMul:=mul_le_mul_of_nonneg_left (sub_le_sub_right htr (a e)) hp.le
    rw [div_mul_cancel₀ _ (sub_ne_zero.2 hu.ne')] at hMul
    exact ⟨mul_pos hp (sub_pos.2 ht.1),hMul.trans_lt (half_lt_self (L.pos e))⟩
  · change radialPull (a e) r t∈Ioo 0 (L.k e)
    rw [radialPull_high hu htr.le]
    exact ⟨hr.trans htr,ht.2⟩

variable {E:trimmed H L (fun _=>0)≃ₜtrimmed H L a}
    (hEi:∀x,(E.symm x:ℂ)=radialMap H L a (fun e=>radialPull (a e) (L.k e/2)) x)

def pulledPath (β:J→trimmed H L a):J→Y:=fun t=>⟨E.symm (β t),(E.symm (β t)).2.1⟩
lemma pulledPath_cont (β:J→trimmed H L a)(hβ:Continuous β):Continuous (pulledPath H L a (E:=E) β):=
  (continuous_subtype_val.comp (E.symm.continuous.comp hβ)).subtype_mk _

include ha hEi in
lemma actual_trim_inverse_formula {x:trimmed H L a}{e:ι}{z:ℂ}(hz:z∈S (L.k e))(heq:P e z=(x:ℂ)):
    (E.symm x:ℂ)=P e (radialLift (radialPull (a e) (L.k e/2)) z):=by
  rw [hEi]
  exact radialMap_eq H L (fun e=>(ha e).1) (fun _=>le_rfl) (pull_maps H L a ha) hz heq

include ha hEi in
/-- Low inverse at a true positive trimmed endpoint. The physical
open neighborhood comes from the actual conformal strip chart, not a
uniform boundary correspondence assertion. -/
theorem actual_trim_inverse_contour_neighborhood (e:ι)(hau:0<a e)
    {z₀:ℂ}(hz₀:z₀.im=a e){ε:ℝ}(hε:0<ε):
    ∃O:Set ℂ,IsOpen O∧P e z₀∈O∧∀x:trimmed H L a,(x:ℂ)∈O→(E.symm x:ℂ)∈P e '' S ε:=by
  let r:=L.k e/2
  let u:=a e
  have hr:0<r:=half_pos (L.pos e)
  have hur:u<r:=(ha e).2
  let δ:=min (u/2) (min ((r-u)/2) (ε*(r-u)/(2*r)))
  have hδ:0<δ:=lt_min (half_pos hau) (lt_min (half_pos (sub_pos.2 hur)) (div_pos (mul_pos hε (sub_pos.2 hur)) (by positivity)))
  have hδu:δ≤u/2:=min_le_left _ _
  have hδr:δ≤(r-u)/2:=(min_le_right _ _).trans (min_le_left _ _)
  have hδε:δ≤ε*(r-u)/(2*r):=(min_le_right _ _).trans (min_le_right _ _)
  let Z:=layer (u-δ) (u+δ)
  have hZ:Z⊆S (L.k e):=fun z hz=>⟨by have hh:u-δ<z.im:=hz.1;linarith,by
    have hz':z.im<u+δ:=hz.2
    have hK:r<L.k e:=half_lt_self (L.pos e);linarith⟩
  have hZH:Z⊆S (h e):=hZ.trans (S_mono ((L.half e).trans (half_le_self (H.pos e).le)))
  have hz0:z₀∈Z:=by change z₀.im∈Ioo (u-δ) (u+δ);rw [hz₀];exact ⟨by dsimp [u];linarith,by dsimp [u];linarith⟩
  refine ⟨P e '' Z,image_open (H.af e) (layer_open _ _) hZH,mem_image_of_mem _ hz0,?_⟩
  intro x hx
  obtain ⟨z,hz,hze⟩:=hx
  have hzS:=hZ hz
  rw [actual_trim_inverse_formula H L a ha hEi hzS hze]
  refine ⟨radialLift (radialPull u r) z,?_,rfl⟩
  have hzu:u<z.im:=x.2.2 e z hzS hze
  have hzr:z.im<r:=by have hh:z.im<u+δ:=hz.2;linarith
  rw [show (radialLift (radialPull u r) z)∈S ε↔radialPull u r z.im∈Ioo 0 ε by
    change ((radialLift (radialPull u r) z).im∈Ioo 0 ε)↔_;rw [radialLift_im]]
  rw [radialPull_low hur hzr.le]
  refine ⟨mul_pos (div_pos hr (sub_pos.2 hur)) (sub_pos.2 hzu),?_⟩
  have hDif:z.im-u<δ:=by have hh:=hz.2;change z.im<u+δ at hh;linarith
  calc r/(r-u)*(z.im-u)<r/(r-u)*δ:=mul_lt_mul_of_pos_left hDif (div_pos hr (sub_pos.2 hur))
    _≤r/(r-u)*(ε*(r-u)/(2*r)):=mul_le_mul_of_nonneg_left hδε (div_pos hr (sub_pos.2 hur)).le
    _=ε/2:=by field_simp [hr.ne',sub_ne_zero.2 hur.ne'] <;> ring
    _<ε:=half_lt_self hε

include ha hEi in
/-- A physical completed thin path approaching the positive contour
has the true specified original marked low tail after inverse trim. -/
theorem actual_trim_inverse_contour_tail (β:J→trimmed H L a)(e:ι)(hau:0<a e)
    {z₀:ℂ}(hz₀:z₀.im=a e)
    (hNear:∀O:Set ℂ,IsOpen O→ P e z₀∈O→ ∃r>0,∀t:J,(t:ℝ)<r→(β t:ℂ)∈O):
    ∀ε>0,∃r>0,∀t:J,(t:ℝ)<r→(pulledPath H L a (E:=E) β t:ℂ)∈P e '' S ε:=by
  intro ε hε
  obtain ⟨O,hO,hz,hLow⟩:=actual_trim_inverse_contour_neighborhood H L a ha hEi e hau hz₀ hε
  obtain ⟨r,hr,hR⟩:=hNear O hO hz
  exact ⟨r,hr,fun t ht=>hLow _ (hR t ht)⟩

include ha hEi in
/-- At the true untrimmed outer end, the radial change is identity
throughout the marked low collar and therefore preserves the tail. -/
theorem actual_trim_inverse_zero_tail (β:J→trimmed H L a)(e:ι)(he:a e=0)
    (hNear:∀ε>0,∃r>0,∀t:J,(t:ℝ)<r→(β t:ℂ)∈P e '' S ε):
    ∀ε>0,∃r>0,∀t:J,(t:ℝ)<r→(pulledPath H L a (E:=E) β t:ℂ)∈P e '' S ε:=by
  intro ε hε
  obtain ⟨r,hr,hR⟩:=hNear (min ε (L.k e)) (lt_min hε (L.pos e))
  refine ⟨r,hr,fun t ht=>?_⟩
  obtain ⟨z,hz,hze⟩:=hR t ht
  have hzS:z∈S (L.k e):=S_mono (min_le_right _ _) hz
  have hPull:(E.symm (β t):ℂ)=P e z:=by
    rw [actual_trim_inverse_formula H L a ha hEi hzS hze,he]
    have hEq:radialPull 0 (L.k e/2) z.im=z.im:=by simp [radialPull]
    rw [radialLift_fixed hEq]
  exact ⟨z,S_mono (min_le_left _ _) hz,hPull.symm⟩

/-- Any pulled genuine nontrivial thin class with the two true low
end markings is represented by an original canonical Arc. -/
theorem actual_pulled_class_marking (hY:IsOpen Y)
    (hCompact:∀C:Set Y,IsCompact C→∀e,(Subtype.val '' C)ᶜ∈N e)
    (β:J→trimmed H L a)(hβ:Continuous β)(hNon:¬PTriv β)(e f:ι)
    (hStart:∀ε>0,∃r>0,∀t:J,(t:ℝ)<r→(pulledPath H L a (E:=E) β t:ℂ)∈P e '' S ε)
    (hFinish:∀ε>0,∃r>0,∀t:J,1-r<(t:ℝ)→(pulledPath H L a (E:=E) β t:ℂ)∈P f '' S ε):
    ∃b:Arc P h,∃B:MarkedPath (Y:=Y) b,b.e=e∧b.f=f∧B.path=pulledPath H L a (E:=E) β:=by
  have hZero:trimmed H L (fun _=>0)=Y:=by ext z;exact ⟨fun hz=>hz.1,fun hz=>⟨hz,fun _ _ hw _=>hw.1⟩⟩
  let Q:trimmed H L a≃ₜY:=E.symm.trans (Homeomorph.setCongr hZero)
  have hEq:Q∘β=pulledPath H L a (E:=E) β:=by funext t;exact Subtype.ext rfl
  have hNon':¬PTriv (pulledPath H L a (E:=E) β):=by
    rw [←hEq]
    exact fun hh=>hNon ((GeneralMultibrot.ActualPrimitiveTrimmedTargetClasses.ptriv_homeomorph_iff Q β).1 hh)
  exact actual_nontrivial_proper_path_marking H L hY e f _ (pulledPath_cont H L a β hβ) hStart hFinish hCompact hNon'

end GeneralMultibrot.ActualPrimitiveTrimmedMarking
end

/- Jointly continuous genuine radial trim motion. The same physical
annular covers and actual low collars are retained; all motion
parameters act through a true open quotient and identity near its
outer support boundary. This enables comparison of finite physical
lift endpoints with marked canonical ideal classes. -/
section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.PrimitiveActualLowSystem GeneralMultibrot.ActualPrimitiveThinCollarHomeomorph
open GeneralMultibrot.ActualPrimitiveTrimmedMarking GeneralMultibrot.PrimitiveProperHomotopyTails
open scoped Classical
namespace GeneralMultibrot.ActualPrimitiveRadialJoint
set_option maxHeartbeats 3500000

variable {ι:Type}[Fintype ι]{Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    (H:Sys Y N P h)(L:LowSystem H)

/-- The actual integer-period low strip projects by a true open
quotient onto the physical layer of the trimmed domain. -/
theorem actual_trim_layer_quotient (a:ι→ℝ)(ha:∀e,0≤a e)(e:ι):
    let X:=trimmed H L a
    let V:Set X:=Subtype.val ⁻¹' (P e '' S (L.k e))
    let Z:=layer (a e) (L.k e)
    ∃Q:Z→V,IsOpenQuotientMap Q∧∀z,(Q z).1.val=P e z:=by
  intro X V Z
  have hZO:IsOpen Z:=layer_open _ _
  let Q:Z→V:=fun z=>⟨⟨P e z,low_layer_to_trimmed H L a ha z.2⟩,⟨z,layer_sub (ha e) z.2,rfl⟩⟩
  have hQs:Surjective Q:=by
    intro x
    obtain ⟨z,hz,hze⟩:=x.2
    have hz':z∈Z:=⟨x.1.2.2 e z hz hze,hz.2⟩
    exact ⟨⟨z,hz'⟩,Subtype.ext (Subtype.ext hze)⟩
  have hQc0:Continuous (fun z:Z=>P e (z:ℂ)):=continuousOn_iff_continuous_domRestrict.1
    ((H.af e).diff.continuousOn.mono ((layer_sub (ha e)).trans (S_mono ((L.half e).trans (half_le_self (H.pos e).le)))))
  have hQc:Continuous Q:=(hQc0.subtype_mk _).subtype_mk _
  have hQo:IsOpenMap Q:=by
    intro A hA
    let B: Set ℂ:=Subtype.val '' A
    have hBo:IsOpen B:=hZO.isOpenMap_subtype_val A hA
    have hBS:B⊆S (h e):=by
      rintro _ ⟨z,hz,rfl⟩
      exact S_mono ((L.half e).trans (half_le_self (H.pos e).le)) (layer_sub (ha e) z.2)
    have he:Q '' A=(fun x:V=>(x.1:ℂ)) ⁻¹' (P e '' B):=by
      ext x;constructor
      · rintro ⟨z,hz,rfl⟩;exact ⟨z,⟨z,hz,rfl⟩,rfl⟩
      · rintro ⟨w,⟨z,hz,rfl⟩,hw⟩;exact ⟨z,hz,Subtype.ext (Subtype.ext hw)⟩
    rw [he]
    exact (image_open (H.af e) hBo hBS).preimage (continuous_subtype_val.comp continuous_subtype_val)
  exact ⟨Q,⟨hQs,hQc,hQo⟩,fun _=>rfl⟩

/-- Joint continuity for arbitrary continuous family of true radial
height changes, with common physical half-collar support. -/
theorem actual_radial_joint_cont {σ:Type}[TopologicalSpace σ]
    (hY:IsOpen Y)(hCompact:∀C:Set ℂ,IsCompact C→C⊆Y→∀i,Cᶜ∈N i)
    {a b:ι→ℝ}(ha:∀e,0≤a e)(hb:∀e,0≤b e)
    (f:σ→ι→ℝ→ℝ)(hf:∀e,Continuous (fun q:σ×ℝ=>f q.1 e q.2))
    (hm:∀s e,MapsTo (f s e) (Ioo (a e) (L.k e)) (Ioo (b e) (L.k e)))
    (hFix:∀s e t,L.k e/2≤t→ f s e t=t):
    Continuous (fun q:σ×trimmed H L a=>radialMap H L a (f q.1) q.2):=by
  let X:=trimmed H L a
  let V(e:ι):Set X:=Subtype.val ⁻¹' (P e '' S (L.k e))
  let G:σ×X→ℂ:=fun q=>radialMap H L a (f q.1) q.2
  have hVo(e:ι):IsOpen (V e):=(image_open (H.af e) (isOpen_S _) (S_mono ((L.half e).trans (half_le_self (H.pos e).le)))).preimage continuous_subtype_val
  have hC(e:ι):ContinuousOn G (univ×ˢV e):=by
    let Z:=layer (a e) (L.k e)
    obtain ⟨Q,hQ,hQeq⟩:=actual_trim_layer_quotient H L a ha e
    let C:σ×V e→ℂ:=fun q=>G (q.1,q.2.1)
    let p:σ×Z→σ×V e:=Prod.map id Q
    have hP:IsOpenQuotientMap p:=IsOpenQuotientMap.id.prodMap hQ
    have hEq:C∘p=fun q:σ×Z=>P e (radialLift (f q.1 e) q.2):=by
      funext q
      exact radialMap_eq H L ha hb (hm q.1) (x:=(Q q.2).1) (layer_sub (ha e) q.2.2) (hQeq q.2).symm
    have hR:Continuous (fun q:σ×Z=>radialLift (f q.1 e) q.2):=by
      unfold radialLift
      have hZ:Continuous (fun q:σ×Z=>(q.2:ℂ)):=continuous_subtype_val.comp continuous_snd
      have hT:= (hf e).comp (continuous_fst.prodMk (continuous_im.comp hZ))
      exact (continuous_ofReal.comp (continuous_re.comp hZ)).add ((continuous_ofReal.comp hT).mul continuous_const)
    have hComp:Continuous (C∘p):=by
      rw [hEq]
      refine (H.af e).diff.continuousOn.comp_continuous hR (fun q=>?_)
      apply S_mono ((L.half e).trans (half_le_self (H.pos e).le))
      apply layer_sub (hb e)
      change (radialLift (f q.1 e) q.2).im∈Ioo (b e) (L.k e)
      rw [radialLift_im];exact hm q.1 e q.2.2
    have hCc:Continuous C:=hP.isQuotientMap.continuous_iff.2 hComp
    let T:↥((univ:Set σ)×ˢV e)→σ×V e:=fun q=>(q.1.1,⟨q.1.2,q.2.2⟩)
    have hTc:Continuous T:=(continuous_fst.comp continuous_subtype_val).prodMk ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
    exact continuousOn_iff_continuous_domRestrict.2 (hCc.comp hTc)
  apply continuous_iff_continuousAt.2
  intro q
  by_cases hq:∃e,q.2∈V e
  · obtain ⟨e,he⟩:=hq
    exact (hC e).continuousAt ((isOpen_univ.prod (hVo e)).mem_nhds ⟨trivial,he⟩)
  · have hNear(e:ι):(q.2:ℂ)∉closure (P e '' S (L.k e/2)):=fun hcl=>hq ⟨e,relative_low_closure H L hY hCompact e
      (half_pos (L.pos e)) (half_lt_self (L.pos e)) ⟨hcl,q.2.2.1⟩⟩
    let A:Set ℂ:=⋂e,(closure (P e '' S (L.k e/2)))ᶜ
    have hAo:IsOpen A:=isOpen_iInter_of_finite fun e=>isClosed_closure.isOpen_compl
    have hqA:(q.2:ℂ)∈A:=mem_iInter.2 hNear
    have hId:∀v:σ×X,(v.2:ℂ)∈A→ G v=(v.2:ℂ):=by
      intro v hv
      change radialMap H L a (f v.1) v.2=(v.2:ℂ)
      by_cases hp:∃ e,(v.2:ℂ)∈P e '' S (L.k e)
      · obtain ⟨e,z,hz,hzEq⟩:=hp
        have hIm:L.k e/2≤z.im:=by
          by_contra! hn
          exact mem_iInter.1 hv e (subset_closure ⟨z,⟨hz.1,hn⟩,hzEq⟩)
        rw [radialMap_eq H L ha hb (hm v.1) hz hzEq,radialLift_fixed (hFix v.1 e _ hIm),hzEq]
      · rw [radialMap,dif_neg hp]
    have hPc:Continuous (fun v:σ×X=>(v.2:ℂ)):=continuous_subtype_val.comp continuous_snd
    exact hPc.continuousAt.congr ((hPc.continuousAt.tendsto.eventually (hAo.mem_nhds hqA)).mono (fun v hv=>(hId v hv).symm))

local notation "I"=>unitInterval

def partialPull (a:ι→ℝ)(s:I)(e:ι)(t:ℝ):ℝ:=(1-(s:ℝ))*t+(s:ℝ)*radialPull (a e) (L.k e/2) t

lemma partialPull_maps (a:ι→ℝ)(ha:∀e,0≤a e∧a e<L.k e/2)(s:I)(e:ι):
    MapsTo (partialPull H L a s e) (Ioo (a e) (L.k e)) (Ioo 0 (L.k e)):=by
  intro t ht
  have h0:t∈Ioo (0:ℝ) (L.k e):=⟨(ha e).1.trans_lt ht.1,ht.2⟩
  have h1:=pull_maps H L a ha e ht
  exact (convex_Ioo _ _) h0 h1 (sub_nonneg.2 s.2.2) s.2.1 (by ring)

/-- True joint inverse trim motion through the original exterior,
from identity to complete inverse pull on the actual low collars. -/
theorem actual_partial_pull_motion (hY:IsOpen Y)(hCompact:∀C:Set ℂ,IsCompact C→C⊆Y→∀i,Cᶜ∈N i)
    (a:ι→ℝ)(ha:∀e,0≤a e∧a e<L.k e/2):
    Continuous (fun q:I×trimmed H L a=>radialMap H L a (partialPull H L a q.1) q.2)∧
    (∀x:trimmed H L a,radialMap H L a (partialPull H L a 0) x=(x:ℂ))∧
    (∀x:trimmed H L a,radialMap H L a (partialPull H L a 1) x=radialMap H L a (fun e=>radialPull (a e) (L.k e/2)) x):=by
  refine ⟨actual_radial_joint_cont H L hY hCompact (fun e=>(ha e).1) (fun _=>le_rfl)
    (partialPull H L a) (fun e=>by unfold partialPull radialPull;fun_prop) (partialPull_maps H L a ha) ?_,?_,?_⟩
  · intro s e t ht
    have hp:=radialPull_high (ha e).2 ht
    rw [partialPull,hp];ring
  · intro x
    by_cases hx:∃e,(x:ℂ)∈P e '' S (L.k e)
    · obtain ⟨e,z,hz,hze⟩:=hx
      rw [radialMap_eq H L (fun e=>(ha e).1) (fun _=>le_rfl) (partialPull_maps H L a ha 0) hz hze]
      have hId:partialPull H L a 0 e z.im=z.im:=by simp [partialPull]
      rw [radialLift_fixed hId,hze]
    · rw [radialMap,dif_neg hx]
  · intro x
    have he:partialPull H L a 1=(fun e=>radialPull (a e) (L.k e/2)):=by funext e t;simp [partialPull]
    rw [he]

end GeneralMultibrot.ActualPrimitiveRadialJoint
end

/- Actual finite lift marking for the trimmed end metric. Lift the
joint inverse trim motion in the original universal annular chart.
At either chosen low collar its lift is forced by covering uniqueness
to be the explicit radial interpolation. Thus a finite target path
whose initial strip lift is low and terminal strip lift is low after
the selected canonical transition really has that original proper
canonical class, not merely nearby terminal coordinates. -/
section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.PrimitiveActualLowSystem GeneralMultibrot.ActualPrimitiveThinCollarHomeomorph
open GeneralMultibrot.ActualPrimitiveTrimmedMarking GeneralMultibrot.ActualPrimitiveRadialJoint
open GeneralMultibrot.PrimitiveProperHomotopyTails GeneralMultibrot.PrimitiveCanonicalProperClass
open GeneralMultibrot.ActualPrimitiveMarkProperPath GeneralMultibrot.RouteArcCount
namespace GeneralMultibrot.ActualPrimitiveTrimmedLiftMark
set_option maxHeartbeats 3500000
local notation "I"=>unitInterval

variable {ι:Type}[Fintype ι]{Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    (H:Sys Y N P h)(L:LowSystem H)(a:ι→ℝ)(ha:∀e,0≤a e∧a e<L.k e/2)

def partialMotion (β:J→trimmed H L a)(q:I×J):Y:=
  ⟨radialMap H L a (partialPull H L a q.1) (β q.2),
    (radialMap_mem H L (fun e=>(ha e).1) (fun _=>le_rfl) (partialPull_maps H L a ha q.1) (β q.2)).1⟩

/-- Joint inverse-trim motion lifts through the actual start chart
with exactly the initial whole path lift, not just one lift point. -/
theorem actual_partial_motion_lift (hY:IsOpen Y)(hCompact:∀C:Set ℂ,IsCompact C→C⊆Y→∀i,Cᶜ∈N i)
    (β:J→trimmed H L a)(hβ:Continuous β)(e:ι)(z:C(J,ℂ))
    (hz:∀t,z t∈S (h e))(hProj:∀t,P e (z t)=(β t:ℂ)):
    ∃U:C(I×J,ℂ),(∀q,U q∈S (h e))∧
      (∀q,P e (U q)=(partialMotion H L a ha β q:ℂ))∧∀t,U (0,t)=z t:=by
  have hF0(t:J):(partialMotion H L a ha β (0,t):ℂ)=(β t:ℂ):=
    (actual_partial_pull_motion H L hY hCompact a ha).2.1 _
  have hF:Continuous (partialMotion H L a ha β):=
    ((actual_partial_pull_motion H L hY hCompact a ha).1.comp (continuous_fst.prodMk (hβ.comp continuous_snd))).subtype_mk _
  let F:C(I×J,Y):=⟨partialMotion H L a ha β,hF⟩
  let t₀:J:=⟨1/2,by norm_num,by norm_num⟩
  letI:ContractibleSpace J:=(convex_Ioo (0:ℝ) 1).contractibleSpace ⟨t₀.val,t₀.property⟩
  letI:LocallyPathConnectedSpace J:=(convex_Ioo (0:ℝ) 1).locallyPathConnectedSpace
  letI:ContractibleSpace I:=(convex_Icc (0:ℝ) 1).contractibleSpace ⟨0,by norm_num,by norm_num⟩
  letI:LocallyPathConnectedSpace I:=(convex_Icc (0:ℝ) 1).locallyPathConnectedSpace
  obtain ⟨G,⟨hG0,hG⟩,_⟩:=(H.af e).actual_cover hY |>.existsUnique_continuousMap_lifts F (0,t₀) ⟨z t₀,hz t₀⟩
    (Subtype.ext ((hProj t₀).trans (hF0 t₀).symm))
  let U:C(I×J,ℂ):=⟨fun q=>G q,G.continuous.subtype_val⟩
  have hU(q:I×J):U q∈S (h e):=(G q).2
  have hUp(q:I×J):P e (U q)=(partialMotion H L a ha β q:ℂ):=congrArg Subtype.val (congrFun hG q)
  have hUE(t:J):U (0,t)=z t:=by
    refine (H.af e).uniq (isPreconnected_univ:IsPreconnected (univ:Set J))
      (U.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn z.continuous.continuousOn
      (fun t _=>hU (0,t)) (fun t _=>by change P e (U (0,t))=P e (z t);rw [hUp,hF0,hProj]) (mem_univ t₀) (congrArg Subtype.val hG0) t trivial
  exact ⟨U,hU,hUp,hUE⟩

/-- At a genuine low collar the arbitrary chart lift of the motion
must equal the explicit partial radial pull in that same chart.
This applies independently to initial and terminal chart lifts. -/
theorem actual_low_motion_coordinate (hY:IsOpen Y)(hCompact:∀C:Set ℂ,IsCompact C→C⊆Y→∀i,Cᶜ∈N i)
    (β:J→trimmed H L a)(e:ι)(t:J)(u:C(I,ℂ))
    (hu:∀s,u s∈S (h e))(hProj:∀s,P e (u s)=(partialMotion H L a ha β (s,t):ℂ))
    (hStart:u 0∈S (L.k e)):
    ∀s,u s=radialLift (partialPull H L a s e) (u 0):=by
  let v:I→ℂ:=fun s=>radialLift (partialPull H L a s e) (u 0)
  have hv:Continuous v:=by unfold v radialLift partialPull;fun_prop
  have hU0:P e (u 0)=(β t:ℂ):=(hProj 0).trans ((actual_partial_pull_motion H L hY hCompact a ha).2.1 _)
  have hvM(s:I):v s∈S (h e):=by
    apply S_mono ((L.half e).trans (half_le_self (H.pos e).le))
    apply layer_sub (a:=0) le_rfl
    change (radialLift (partialPull H L a s e) (u 0)).im∈Ioo 0 (L.k e)
    rw [radialLift_im]
    exact partialPull_maps H L a ha s e ⟨(β t).2.2 e (u 0) hStart hU0,hStart.2⟩
  have hvP(s:I):P e (v s)=(partialMotion H L a ha β (s,t):ℂ):=
    (radialMap_eq H L (fun e=>(ha e).1) (fun _=>le_rfl) (partialPull_maps H L a ha s) hStart hU0).symm
  have he:u 0=v 0:= (radialLift_fixed (show partialPull H L a 0 e (u 0).im=(u 0).im from by simp [partialPull])).symm
  exact fun s=>(H.af e).uniq (isPreconnected_univ:IsPreconnected (univ:Set I)) u.continuous.continuousOn hv.continuousOn
    (fun s _=>hu s) (fun s _=>(hProj s).trans (hvP s).symm) (mem_univ (0:I)) he s trivial

include ha in
/-- Finite low coordinates in the original start chart and in a
selected original terminal transition give the exact original marked
class after inverse trim, by actual simultaneous lift comparison. -/
theorem actual_trim_selected_class (hY:IsOpen Y)(hCompact:∀C:Set ℂ,IsCompact C→C⊆Y→∀i,Cᶜ∈N i)
    {E:trimmed H L (fun _=>0)≃ₜtrimmed H L a}
    (hEi:∀x,(E.symm x:ℂ)=radialMap H L a (fun e=>radialPull (a e) (L.k e/2)) x)
    (β:J→trimmed H L a)(hβ:Continuous β)(b:Arc P h)(z:C(J,ℂ))
    (hz:∀t,z t∈S (h b.e))(hProj:∀t,P b.e (z t)=(β t:ℂ))
    (hStart:∀ε>0,∃r>0,∀t:J,(t:ℝ)<r→z t∈S (L.k b.e)∧radialPull (a b.e) (L.k b.e/2) (z t).im<ε)
    (hFinish:∀ε>0,∃r>0,∀t:J,1-r<(t:ℝ)→b.T (z t)∈S (L.k b.f)∧radialPull (a b.f) (L.k b.f/2) (b.T (z t)).im<ε):
    ∃B:MarkedPath (Y:=Y) b,B.path=pulledPath H L a (E:=E) β:=by
  obtain ⟨U,hUm,hUp,hU0⟩:=actual_partial_motion_lift H L a ha hY hCompact β hβ b.e z hz hProj
  let V:C(J,ℂ):=⟨fun t=>U (1,t),U.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have hPV(t:J):P b.e (V t)=(pulledPath H L a (E:=E) β t:ℂ):=by
    dsimp [V,pulledPath]
    rw [hUp]
    change radialMap H L a (partialPull H L a 1) (β t)=(E.symm (β t):ℂ)
    rw [(actual_partial_pull_motion H L hY hCompact a ha).2.2,hEi]
  have hS:∀ε>0,∃r>0,∀t:J,(t:ℝ)<r→(V t).im<ε:=by
    intro ε hε
    obtain ⟨r,hr,hR⟩:=hStart ε hε
    refine ⟨r,hr,fun t ht=>?_⟩
    let u:C(I,ℂ):=⟨fun s=>U (s,t),U.continuous.comp (continuous_id.prodMk continuous_const)⟩
    have hStart':u 0∈S (L.k b.e):=by change U (0,t)∈_;rw [hU0];exact (hR t ht).1
    have he:=actual_low_motion_coordinate H L a ha hY hCompact β b.e t u (fun s=>hUm (s,t)) (fun s=>hUp (s,t)) hStart' 1
    change (U (1,t)).im<ε
    rw [show U (1,t)=radialLift (partialPull H L a 1 b.e) (U (0,t)) from he,radialLift_im,hU0]
    simpa [partialPull] using (hR t ht).2
  have hF:∀ε>0,∃r>0,∀t:J,1-r<(t:ℝ)→(b.T (V t)).im<ε:=by
    intro ε hε
    obtain ⟨r,hr,hR⟩:=hFinish ε hε
    refine ⟨r,hr,fun t ht=>?_⟩
    let u:C(I,ℂ):=⟨fun s=>b.T (U (s,t)),b.L.d.continuousOn.comp_continuous
      (U.continuous.comp (continuous_id.prodMk continuous_const)) (fun s=>hUm (s,t))⟩
    have hStart':u 0∈S (L.k b.f):=by change b.T (U (0,t))∈_;rw [hU0];exact (hR t ht).1
    have hPu(s:I):P b.f (u s)=(partialMotion H L a ha β (s,t):ℂ):=(b.L.c _ (hUm (s,t))).trans (hUp (s,t))
    have he:=actual_low_motion_coordinate H L a ha hY hCompact β b.f t u (fun s=>b.L.m (hUm (s,t))) hPu hStart' 1
    change (b.T (U (1,t))).im<ε
    rw [show b.T (U (1,t))=radialLift (partialPull H L a 1 b.f) (b.T (U (0,t))) from he,radialLift_im,hU0]
    simpa [partialPull] using (hR t ht).2
  exact ⟨⟨pulledPath H L a (E:=E) β,V,fun t=>hUm (1,t),hPV,hS,hF⟩,rfl⟩

include ha in
/-- The forbidden alternative: if both finite chart tails lift low
in the SAME start chart after inverse trim, the class is genuinely
trivial in the original punctured surface. -/
theorem actual_trim_same_chart_trivial (hY:IsOpen Y)(hCompact:∀C:Set ℂ,IsCompact C→C⊆Y→∀i,Cᶜ∈N i)
    {E:trimmed H L (fun _=>0)≃ₜtrimmed H L a}
    (hEi:∀x,(E.symm x:ℂ)=radialMap H L a (fun e=>radialPull (a e) (L.k e/2)) x)
    (β:J→trimmed H L a)(hβ:Continuous β)(e:ι)(z:C(J,ℂ))
    (hz:∀t,z t∈S (h e))(hProj:∀t,P e (z t)=(β t:ℂ))
    (hStart:∀ε>0,∃r>0,∀t:J,(t:ℝ)<r→z t∈S (L.k e)∧radialPull (a e) (L.k e/2) (z t).im<ε)
    (hFinish:∀ε>0,∃r>0,∀t:J,1-r<(t:ℝ)→z t∈S (L.k e)∧radialPull (a e) (L.k e/2) (z t).im<ε):
    PTriv (pulledPath H L a (E:=E) β):=by
  obtain ⟨U,hUm,hUp,hU0⟩:=actual_partial_motion_lift H L a ha hY hCompact β hβ e z hz hProj
  let V:C(J,ℂ):=⟨fun t=>U (1,t),U.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have hPV(t:J):P e (V t)=(pulledPath H L a (E:=E) β t:ℂ):=by
    dsimp [V,pulledPath]
    rw [hUp]
    change radialMap H L a (partialPull H L a 1) (β t)=(E.symm (β t):ℂ)
    rw [(actual_partial_pull_motion H L hY hCompact a ha).2.2,hEi]
  have hEnd(ε:ℝ)(t:J)(ht:z t∈S (L.k e)∧radialPull (a e) (L.k e/2) (z t).im<ε):(V t).im<ε:=by
    let u:C(I,ℂ):=⟨fun s=>U (s,t),U.continuous.comp (continuous_id.prodMk continuous_const)⟩
    have hStart':u 0∈S (L.k e):=by change U (0,t)∈_;rw [hU0];exact ht.1
    have he:=actual_low_motion_coordinate H L a ha hY hCompact β e t u (fun s=>hUm (s,t)) (fun s=>hUp (s,t)) hStart' 1
    change (U (1,t)).im<ε
    rw [show U (1,t)=radialLift (partialPull H L a 1 e) (U (0,t)) from he,radialLift_im,hU0]
    simpa [partialPull] using ht.2
  refine actual_both_low_trivial H e _ V (fun t=>hUm (1,t)) hPV ?_ ?_ ?_
  · intro ε hε;obtain ⟨r,hr,hR⟩:=hStart ε hε;exact ⟨r,hr,fun t ht=>hEnd _ _ (hR t ht)⟩
  · intro ε hε;obtain ⟨r,hr,hR⟩:=hFinish ε hε;exact ⟨r,hr,fun t ht=>hEnd _ _ (hR t ht)⟩
  · intro C hC e
    exact hCompact (Subtype.val '' C) (hC.image continuous_subtype_val) (by rintro _ ⟨x,hx,rfl⟩;exact x.2) e

end GeneralMultibrot.ActualPrimitiveTrimmedLiftMark
end

/- Actual simultaneous thin-system choice. Every prescribed positive
middle strip band in every true canonical annular cover has compact
physical image modulo its actual integer turn. All finite marked
end neighborhoods can be made small enough to avoid this compact
physical union. Hence a lifted terminal point in *any* thin end
collar is either genuinely low or genuinely near the far line,
uniformly across all source segments. -/
section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.PrimitiveActualLowSystem GeneralMultibrot.PrimitiveActualLowCoverLift
namespace GeneralMultibrot.ActualPrimitiveThinSystem
set_option maxHeartbeats 2500000

/-- Actual low collars below *arbitrary* prescribed positive heights,
with verified global compact-core and covering/periodic properties. -/
theorem actual_low_system_below {p:ℕ}{U:Set ℂ}{K:Fin p→Set ℂ}
    (D:PhysicalHoles U K){P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}
    (H:Sys (physicalDomain U K) (physicalF U K) P h)
    (E:EndExhaustion (U:=U) (K:=K) P h)
    (b:Option (Fin p)→ℝ)(hb:∀i,0<b i):
    ∃L:LowSystem H,∀i,L.k i<b i:=by
  choose k hk hkhalf hkl using fun e=>exists_low_lift (H.af e) D.openDomain
  let k':Option (Fin p)→ℝ:=fun i=>min (k i) (b i)/2
  have hk' i:0<k' i:=half_pos (lt_min (hk i) (hb i))
  have hk'k i:k' i≤k i:=(half_lt_self (lt_min (hk i) (hb i))).le.trans (min_le_left _ _)
  have hk'h i:k' i≤h i/2:=(hk'k i).trans (hkhalf i)
  refine ⟨⟨k',hk',hk'h,fun i=>(hkl i (k' i) (hk' i) (hk'k i)).1,
    fun i=>(hkl i (k' i) (hk' i) (hk'k i)).2,
    actual_compact_individual D H E k' hk' (fun i=>(hk'h i).trans (half_le_self (H.pos i).le))⟩,?_⟩
  exact fun i=>(half_lt_self (lt_min (hk i) (hb i))).trans_le (min_le_right _ _)

/-- A common physical thin choice avoiding all genuine middle bands.
No uniform cutoff across unrelated maps is needed; all finite
families and the same actual canonical system are retained. -/
theorem actual_thin_ends_avoid_all_middle {p:ℕ}{U:Set ℂ}{K:Fin p→Set ℂ}
    (D:PhysicalHoles U K){P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}
    (H:Sys (physicalDomain U K) (physicalF U K) P h)
    (E:EndExhaustion (U:=U) (K:=K) P h)
    (δ:Option (Fin p)→ℝ)(hδ:∀i,0<δ i∧δ i<h i/2):
    ∃ L:LowSystem H,(∀i,L.k i<δ i)∧
      ∀i j z w,z∈S (h i)→w∈S (L.k j)→P i z=P j w→
        z.im<δ i∨h i-δ i<z.im:=by
  let T:Option (Fin p)→Set ℂ:=fun i=>Icc (0:ℝ) 1 ×ℂ Icc (δ i) (h i-δ i)
  have hTS(i:Option (Fin p)):T i⊆S (h i):=fun z hz=>⟨(hδ i).1.trans_le hz.2.1,
    hz.2.2.trans_lt (sub_lt_self _ (hδ i).1)⟩
  let C:=⋃i,P i '' T i
  have hCc:IsCompact C:=isCompact_iUnion fun i=>
    (isCompact_Icc.reProdIm isCompact_Icc).image_of_continuousOn ((H.af i).diff.continuousOn.mono (hTS i))
  have hCY:C⊆physicalDomain U K:=by
    intro z hz
    obtain ⟨i,w,hw,rfl⟩:=mem_iUnion.1 hz
    exact (H.af i).maps (hTS i hw)
  have hAvoid(i:Option (Fin p)):Cᶜ∈physicalF U K i:=by
    cases i with
    | none=>exact ⟨C,fun z hz=>(hCY hz).1,hCc,subset_rfl⟩
    | some j=>
      apply hCc.isClosed.isOpen_compl.mem_nhdsSet.mpr
      intro z hz hc
      exact (hCY hc).2 (mem_iUnion.2 ⟨j,hz⟩)
  choose e he heLow using fun i=>(H.af i).low Cᶜ (hAvoid i)
  obtain ⟨L,hL⟩:=actual_low_system_below D H E (fun i=>min (δ i) (e i))
    (fun i=>lt_min (hδ i).1 (he i))
  refine ⟨L,fun i=>(hL i).trans_le (min_le_left _ _),?_⟩
  intro i j z w hz hw heq
  have hwC:P j w∉C:=heLow j w (S_mono ((L.half j).trans (half_le_self (H.pos j).le)) hw)
    (hw.2.trans ((hL j).trans_le (min_le_right _ _)))
  by_contra! hn
  let n:ℤ:=-⌊z.re⌋
  let v:=z+(n:ℂ)
  have hvT:v∈T i:=by
    change v.re∈Icc (0:ℝ) 1∧v.im∈Icc (δ i) (h i-δ i)
    have hvr:v.re=z.re-(⌊z.re⌋:ℝ):=by simp [v,n,sub_eq_add_neg]
    have hvi:v.im=z.im:=by simp [v]
    rw [hvr,hvi]
    exact ⟨⟨sub_nonneg.2 (Int.floor_le _),(Int.fract_lt_one _).le⟩,hn⟩
  have hvP:P i v=P i z:=(H.af i).per hz n
  exact hwC (heq ▸ hvP ▸ mem_iUnion.2 ⟨i,v,hvT,rfl⟩)

end GeneralMultibrot.ActualPrimitiveThinSystem
end

/- Compact ideal far interval cutoff in the original actual canonical
strip. All selected classes receive a single positive cutoff after
the finite list is fixed. A physical terminal point in the resulting
upper rectangle has the true selected terminal chart lift low, as
required for actual class exclusion and finite trimmed gap density. -/
section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.PrimitiveActualLowSystem GeneralMultibrot.PrimitiveProperHomotopyTails
open GeneralMultibrot.ActualPrimitiveThinCollarHomeomorph GeneralMultibrot.ActualPrimitiveTrimmedMarking
open GeneralMultibrot.ActualPrimitiveTrimmedLiftMark GeneralMultibrot.ActualPrimitiveMarkProperPath
open GeneralMultibrot.RouteArcCount GeneralMultibrot.PrimitiveCanonicalProperClass
namespace GeneralMultibrot.ActualPrimitiveTerminalFarCut
set_option maxHeartbeats 2800000

variable {ι:Type}{Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}(H:Sys Y N P h)

include H in
/-- Every compact subinterval of the actual selected ideal far
interval has its whole narrow upper rectangle mapped to any prescribed
low terminal strip height. This is uniform by compact thickening,
not a presumed boundary function continuity. -/
theorem actual_far_rectangle_low (a:Arc P h){l r k:ℝ}(hJ:Icc l r⊆a.J)(hk:0<k):
    ∃δ>0,∀z∈S (h a.e),z.re∈Icc l r→h a.e-δ<z.im→(a.T z).im<k:=by
  obtain ⟨_,_,_,_,C⟩:=H.cf a.L a.N
  let Q:Set ℂ:={z|z.im<k}
  have hQo:IsOpen Q:=isOpen_lt continuous_im continuous_const
  let D:Set ℂ:=(fun x:ℝ=>(x:ℂ)+(h a.e:ℂ)*I) '' Icc l r
  have hD:IsCompact D:=isCompact_Icc.image (by fun_prop)
  let V:Set ℂ:=interior ((a.T ⁻¹' Q)∪(S (h a.e))ᶜ)
  have hDV:D⊆V:=by
    rintro z ⟨x,hx,rfl⟩
    have hxJ:x∈Jv (h a.e) (h a.f) a.T:=hJ hx
    obtain ⟨y,hy⟩:=C.lim_up a.L.m hxJ
    have hyQ:(y:ℂ)∈Q:=by simp [Q,hk]
    have hNear:=hy.eventually (hQo.mem_nhds hyQ)
    obtain ⟨W,hW,hWT⟩:=mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hNear
    apply mem_interior_iff_mem_nhds.2
    refine mem_of_superset hW fun w hw=>?_ 
    by_cases hwS:w∈S (h a.e)
    · exact Or.inl (hWT ⟨hw,hwS⟩)
    · exact Or.inr hwS
  obtain ⟨δ,hδ,hThick⟩:=hD.exists_thickening_subset_open isOpen_interior hDV
  refine ⟨δ,hδ,fun z hz hx hy=>?_⟩
  have hNear:z∈Metric.thickening δ D:=by
    refine Metric.mem_thickening_iff.2 ⟨(z.re:ℂ)+(h a.e:ℂ)*I,⟨z.re,hx,rfl⟩,?_⟩
    rw [dist_eq_norm,show z-((z.re:ℂ)+(h a.e:ℂ)*I)=((z.im-h a.e:ℝ):ℂ)*I by apply Complex.ext <;> simp,
      norm_mul,norm_I,mul_one,norm_real,Real.norm_of_nonpos (sub_nonpos.2 hz.2.le)]
    linarith
  exact (interior_subset (hThick hNear)).resolve_right (fun he=>he hz)

end GeneralMultibrot.ActualPrimitiveTerminalFarCut
end

/- Actual one-seed propagation of a finite trimmed chart end. The
physical tail is wholly in a genuine low collar, so one low lift
point forces the entire connected tail into the SAME low chart.
The explicit inverse trim is then compared with actual arbitrarily
low physical pulled representatives. No fake extension of ideal
endpoint coordinates is used. -/
section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.PrimitiveActualLowSystem GeneralMultibrot.ActualPrimitiveThinCollarHomeomorph
open GeneralMultibrot.ActualPrimitiveTrimmedMarking GeneralMultibrot.ActualPrimitiveTrimmedLiftMark
open GeneralMultibrot.ActualPrimitiveMarkProperPath GeneralMultibrot.RouteArcCount
open GeneralMultibrot.PrimitiveProperHomotopyTails
namespace GeneralMultibrot.ActualPrimitiveTrimmedTailSeeds
set_option maxHeartbeats 2800000

variable {ι:Type}[Fintype ι]{Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
  (H:Sys Y N P h)(L:LowSystem H)(a:ι→ℝ)(ha:∀e,0≤a e∧a e<L.k e/2)
  {E:trimmed H L (fun _=>0)≃ₜtrimmed H L a}
  (hEi:∀x,(E.symm x:ℂ)=radialMap H L a (fun e=>radialPull (a e) (L.k e/2)) x)
  (β:J→trimmed H L a)(e:ι)(z:C(J,ℂ))(hz:∀t,z t∈S (h e))(hProj:∀t,P e (z t)=(β t:ℂ))

include hz hProj in
/-- Exact finite-horizon branch access after true inverse trim.
Works at either endpoint of the actual physical gap; the time
interval may be arbitrarily short, and the chosen seed may be any
point of that interval. -/
theorem actual_trim_low_interval_from_seed {B:Set ℝ}(hB:Convex ℝ B)(t₀:J)
    (ht₀:(t₀:ℝ)∈B)(hz₀:z t₀∈S (L.k e))
    (hTail:∀t:J,(t:ℝ)∈B→(β t:ℂ)∈P e '' S (L.k e)):
    ∀t:J,(t:ℝ)∈B→z t∈S (L.k e):=by
  intro t ht
  exact actual_low_lift_stays_between H L e z hz t₀ t hz₀ (fun u hu=>by
    rw [hProj]
    exact hTail u (hB.ordConnected.uIcc_subset ht₀ ht hu))

include ha hEi hProj in
/-- Once an original physical tail has been identified and its actual
trimmed lift remains low, equality of genuine low fibers forces the
inversely trimmed height to tend to zero. -/
theorem actual_trim_low_height_compare {t:J}{ε:ℝ}(hLow:z t∈S (L.k e))
    (hPull:(pulledPath H L a (E:=E) β t:ℂ)∈P e '' S (min ε (L.k e))):
    radialPull (a e) (L.k e/2) (z t).im<ε:=by
  let v:=radialLift (radialPull (a e) (L.k e/2)) (z t)
  have hV:v∈S (L.k e):=by
    change (v.im∈Ioo 0 (L.k e))
    dsimp [v];rw [radialLift_im]
    exact pull_maps H L a ha e ⟨(β t).2.2 e _ hLow (hProj t),hLow.2⟩
  obtain ⟨w,hw,hwp⟩:=hPull
  have hW:w∈S (L.k e):=S_mono (min_le_right _ _) hw
  have hVp:P e v=(pulledPath H L a (E:=E) β t:ℂ):=
    (actual_trim_inverse_formula H L a ha hEi hLow (hProj t)).symm
  obtain ⟨n,hn⟩:=L.fibers e v hV w hW (hVp.trans hwp.symm)
  have hIm:w.im=v.im:=by simpa using congrArg im hn
  rw [←radialLift_im (f:=radialPull (a e) (L.k e/2)) (z:=z t)]
  change v.im<ε
  rw [←hIm]
  exact hw.2.trans_le (min_le_left _ _)

include ha hEi hz hProj in
/-- A single genuine low lift point on the finite late tail gives
the terminal marking required by the exact original trim class. -/
theorem actual_trim_finish_from_seed {r:ℝ}(hr:0<r)(t₀:J)(ht₀:1-r<(t₀:ℝ))
    (hz₀:z t₀∈S (L.k e))
    (hTail:∀t:J,1-r<(t:ℝ)→(β t:ℂ)∈P e '' S (L.k e))
    (hPull:∀ε>0,∃s>0,∀t:J,1-s<(t:ℝ)→(pulledPath H L a (E:=E) β t:ℂ)∈P e '' S ε):
    ∀ε>0,∃s>0,∀t:J,1-s<(t:ℝ)→z t∈S (L.k e)∧radialPull (a e) (L.k e/2) (z t).im<ε:=by
  have hLow:=actual_trim_low_interval_from_seed H L a β e z hz hProj (B:=Ioi (1-r))
    (convex_Ioi _) t₀ ht₀ hz₀ hTail
  intro ε hε
  obtain ⟨s,hs,hPS⟩:=hPull (min ε (L.k e)) (lt_min hε (L.pos e))
  refine ⟨min s r,lt_min hs hr,fun t ht=>?_⟩
  have htR:1-r<(t:ℝ):=by linarith [min_le_right s r]
  have htS:1-s<(t:ℝ):=by linarith [min_le_left s r]
  exact ⟨hLow t htR,actual_trim_low_height_compare H L a ha hEi β e z hProj (hLow t htR) (hPS t htS)⟩

include ha hEi hz hProj in
/-- The initial endpoint version, used to choose the genuine start
sheet for an arbitrary finite projected gap. -/
theorem actual_trim_start_from_seed {r:ℝ}(hr:0<r)(t₀:J)(ht₀:(t₀:ℝ)<r)
    (hz₀:z t₀∈S (L.k e))
    (hTail:∀t:J,(t:ℝ)<r→(β t:ℂ)∈P e '' S (L.k e))
    (hPull:∀ε>0,∃s>0,∀t:J,(t:ℝ)<s→(pulledPath H L a (E:=E) β t:ℂ)∈P e '' S ε):
    ∀ε>0,∃s>0,∀t:J,(t:ℝ)<s→z t∈S (L.k e)∧radialPull (a e) (L.k e/2) (z t).im<ε:=by
  have hLow:=actual_trim_low_interval_from_seed H L a β e z hz hProj (B:=Iio r)
    (convex_Iio _) t₀ ht₀ hz₀ hTail
  intro ε hε
  obtain ⟨s,hs,hPS⟩:=hPull (min ε (L.k e)) (lt_min hε (L.pos e))
  refine ⟨min s r,lt_min hs hr,fun t ht=>?_⟩
  have htR:(t:ℝ)<r:=ht.trans_le (min_le_right _ _)
  have htS:(t:ℝ)<s:=ht.trans_le (min_le_left _ _)
  exact ⟨hLow t htR,actual_trim_low_height_compare H L a ha hEi β e z hProj (hLow t htR) (hPS t htS)⟩

end GeneralMultibrot.ActualPrimitiveTrimmedTailSeeds
end

/- Actual omitted terminal coordinates for a finite projected gap.
Once a late physical point is in its true small end collar, a low
lift in the original start chart would make the class trivial. A
selected compact far interval instead gives the genuine selected
class (up to the literal integer deck shift), by marked inverse trim.
Neither is possible for an unselected essential gap. -/
section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.PrimitiveActualLowSystem GeneralMultibrot.ActualPrimitiveThinCollarHomeomorph
open GeneralMultibrot.ActualPrimitiveTrimmedMarking GeneralMultibrot.ActualPrimitiveTrimmedLiftMark
open GeneralMultibrot.ActualPrimitiveTrimmedTailSeeds GeneralMultibrot.ActualPrimitiveTerminalFarCut
open GeneralMultibrot.PrimitiveProperHomotopyTails GeneralMultibrot.PrimitiveCanonicalProperClass
open GeneralMultibrot.ActualPrimitiveMarkProperPath GeneralMultibrot.RouteArcCount
open GeneralMultibrot.CanonicalPeriodicGapArea
namespace GeneralMultibrot.ActualPrimitiveSelectedFarExclusion
set_option maxHeartbeats 4000000

variable {ι:Type}[Fintype ι]{Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
  (H:Sys Y N P h)(L:LowSystem H)(a:ι→ℝ)(ha:∀e,0≤a e∧a e<L.k e/2)
  {E:trimmed H L (fun _=>0)≃ₜtrimmed H L a}
  (hEi:∀x,(E.symm x:ℂ)=radialMap H L a (fun e=>radialPull (a e) (L.k e/2)) x)
  (hY:IsOpen Y)(hCompact:∀C:Set ℂ,IsCompact C→C⊆Y→∀i,Cᶜ∈N i)

include ha hEi hY hCompact in
/-- The actual projected nontrivial gap cannot have either a same
start-chart low terminal point or any of the selected compact far
intervals at a sufficiently high terminal point. The endpoint
chart is determined by the actual physical tail, not by a chosen
combinatorial label. -/
theorem actual_projected_terminal_exclusion {κ:Type}[Fintype κ](b:κ→Arc P h)(l r:κ→ℝ)
    (e f:ι)(hBE:∀i,(b i).e=e)(hJ:∀i,Icc (l i) (r i)⊆(b i).J)
    (δ:ℝ)(hδ:0<δ)(hδL:δ≤L.k e)
    (hFar:∀i,∀w∈S (h (b i).e),w.re∈Icc (l i) (r i)→h (b i).e-δ<w.im→(b i).T w∈S (L.k (b i).f))
    (β:J→trimmed H L a)(hβ:Continuous β)(z:C(J,ℂ))(hz:∀t,z t∈S (h e))(hProj:∀t,P e (z t)=(β t:ℂ))
    (hStart:∀ε>0,∃u>0,∀t:J,(t:ℝ)<u→z t∈S (L.k e)∧radialPull (a e) (L.k e/2) (z t).im<ε)
    (hNon:¬PTriv (pulledPath H L a (E:=E) β))
    (hNoSel:∀i,¬∃B:MarkedPath (Y:=Y) (b i),B.path=pulledPath H L a (E:=E) β)
    {s:ℝ}(hs:0<s)(hTail:∀t:J,1-s<(t:ℝ)→(β t:ℂ)∈P f '' S (L.k f))
    (hPull:∀ε>0,∃s>0,∀t:J,1-s<(t:ℝ)→(pulledPath H L a (E:=E) β t:ℂ)∈P f '' S ε)
    (t₁:J)(ht₁:1-s<(t₁:ℝ))
    (hAlt:(z t₁).im<δ∨h e-δ<(z t₁).im):
    h e-δ<(z t₁).im∧-(z t₁).re∈Cm (fun i=> -r i) (fun i=> -l i):=by
  have hLowImpossible:¬z t₁∈S (L.k e):=by
    intro hLo
    have hEf:e=f:=by
      by_contra hne
      let w:Y:=⟨β t₁,(β t₁).2.1⟩
      have h1:w∈O H L e:=⟨z t₁,hLo,hProj t₁⟩
      have h2:w∈O H L f:=hTail t₁ ht₁
      exact (disjoint_left.1 (Odisj H L hne)) h1 h2
    have hF:=actual_trim_finish_from_seed H L a ha hEi β e z hz hProj hs t₁ ht₁ hLo
      (by simpa [hEf] using hTail) (by simpa [hEf] using hPull)
    exact hNon (actual_trim_same_chart_trivial H L a ha hY hCompact hEi β hβ e z hz hProj hStart hF)
  have hHigh:h e-δ<(z t₁).im:=hAlt.resolve_left (fun hLow=>hLowImpossible ⟨(hz t₁).1,hLow.trans_le hδL⟩)
  refine ⟨hHigh,?_⟩
  intro i n hn
  have hReal:(z t₁).re+(n:ℝ)∈Icc (l i) (r i):=by
    exact ⟨by linarith [hn.2],by linarith [hn.1]⟩
  let w:C(J,ℂ):=⟨fun u=>z u+(n:ℂ),z.continuous.add continuous_const⟩
  have hW(u:J):w u∈S (h (b i).e):=by rw [hBE];exact CanonicalIdeal.add_mem (hz u) n
  have hWP(u:J):P (b i).e (w u)=(β u:ℂ):=by rw [hBE];exact ((H.af e).per (hz u) n).trans (hProj u)
  let v:C(J,ℂ):=⟨fun u=>(b i).T (w u),(b i).L.d.continuousOn.comp_continuous w.continuous hW⟩
  have hV(u:J):v u∈S (h (b i).f):=(b i).L.m (hW u)
  have hVP(u:J):P (b i).f (v u)=(β u:ℂ):=((b i).L.c _ (hW u)).trans (hWP u)
  have hV₀:v t₁∈S (L.k (b i).f):=hFar i _ (hW t₁) (by simpa [w] using hReal) (by simpa [w,hBE] using hHigh)
  have hEf:(b i).f=f:=by
    by_contra hne
    let p:Y:=⟨β t₁,(β t₁).2.1⟩
    have h1:p∈O H L (b i).f:=⟨v t₁,hV₀,hVP t₁⟩
    have h2:p∈O H L f:=hTail t₁ ht₁
    exact (disjoint_left.1 (Odisj H L hne)) h1 h2
  have hStartW:∀ε>0,∃u>0,∀t:J,(t:ℝ)<u→w t∈S (L.k (b i).e)∧
      radialPull (a (b i).e) (L.k (b i).e/2) (w t).im<ε:=by
    intro ε hε
    obtain ⟨u,hu,hU⟩:=hStart ε hε
    exact ⟨u,hu,fun t ht=>by simpa [w,hBE,S] using hU t ht⟩
  have hFinishV:=actual_trim_finish_from_seed H L a ha hEi β (b i).f v hV hVP hs t₁ ht₁ hV₀
    (by simpa [hEf] using hTail) (by simpa [hEf] using hPull)
  exact hNoSel i (actual_trim_selected_class H L a ha hY hCompact hEi β hβ (b i) w hW hWP hStartW hFinishV)

end GeneralMultibrot.ActualPrimitiveSelectedFarExclusion
end

/- The key physical ideal-interval estimate X = W-2 ≤ |J|/h,
not the opposite elementary inequality |J|/h ≤ W. Apply the true
strip-end test to each vertical line of the actual conformal
rectangle, integrate, and use the univalent length-area theorem in
the normalized strip. This is the exact missing direction for the
source Base.end_metric selected interval deficit. -/
section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped ENNReal
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.FoliatedRectangleFlow GeneralMultibrot.PrimitiveQuantitative
namespace GeneralMultibrot.ActualPrimitiveIdealWidthUpper
set_option maxHeartbeats 4000000

/-- The full conformal rectangle of the true interval pair has width
at most its normalized ordinary interval length plus two. -/
theorem actual_ideal_rectangle_width_upper {h a b W:ℝ}{Φ Ψ:ℂ→ℂ}
    (q:QU h a b W Φ Ψ)(hh:0<h)(hab:a<b):W≤(b-a)/h+2:=by
  classical
  let D:=Bx W
  let G:ℂ→ℂ:=fun z=>Φ z/(h:ℂ)
  let C:Set ℝ:=Icc (a/h) (b/h)
  have hC:C.Nonempty:=nonempty_Icc.2 (div_le_div_of_nonneg_right hab.le hh.le)
  have hGd:DifferentiableOn ℂ G D:=q.d.div_const _
  have hGi:InjOn G D:=by
    intro z hz w hw he
    have hhC:(h:ℂ)≠0:=by exact_mod_cast hh.ne'
    have he':Φ z=Φ w:=(div_left_inj₀ hhC).1 he
    rw [←q.l z hz,he',q.l w hw]
  have hGm:MapsTo G D (S 1):=by
    intro z hz
    change (Φ z/(h:ℂ)).im∈Ioo 0 1
    rw [Complex.div_ofReal_im]
    exact ⟨div_pos (q.m hz).1 hh,(div_lt_one hh).2 (q.m hz).2⟩
  let E:=D∩{z|infDist (G z).re C≤1}
  have hF:ContinuousOn (fun z=>infDist (G z).re C) D:=
    (continuous_infDist_pt C).comp_continuousOn (continuous_re.comp_continuousOn hGd.continuousOn)
  have hFM:Measurable (D.piecewise (fun z=>infDist (G z).re C) (fun _=>0)):=
    hF.measurable_piecewise continuous_const.continuousOn (isOpen_Bx W).measurableSet
  have hE:MeasurableSet E:=by
    convert (isOpen_Bx W).measurableSet.inter (hFM measurableSet_Iic) using 1
    ext z
    constructor
    · rintro ⟨hz,hw⟩;exact ⟨hz,by simpa [piecewise_eq_of_mem D _ _ hz] using hw⟩
    · rintro ⟨hz,hw⟩;exact ⟨hz,by simpa [piecewise_eq_of_mem D _ _ hz] using hw⟩
  have hEd:E⊆D:=inter_subset_left
  have hLine(s:ℝ)(hs:s∈Ioo 0 W):1≤∫⁻t:ℝ,E.indicator (fun z=>ENNReal.ofReal ‖deriv G z‖) ((s:ℂ)+t*I):=by
    let f:ℝ→ℂ:=fun t=>G ((s:ℂ)+t*I)
    let v:ℝ→ℂ:=fun t=>deriv G ((s:ℂ)+t*I)*I
    let x:ℝ→ℝ:=fun t=>(f t).re
    let y:ℝ→ℝ:=fun t=>(f t).im
    let x':ℝ→ℝ:=fun t=>(v t).re
    let y':ℝ→ℝ:=fun t=>(v t).im
    have hf(t:ℝ)(ht:t∈Ioo 0 1):HasDerivAt f (v t) t:=leaf_deriv (hGd.differentiableAt ((isOpen_Bx W).mem_nhds (CanonicalIdeal.bx_pt hs ht)))
    have hx(t:ℝ)(ht:t∈Ioo 0 1):HasDerivAt x (x' t) t:=reCLM.hasFDerivAt.comp_hasDerivAt t (hf t ht)
    have hy(t:ℝ)(ht:t∈Ioo 0 1):HasDerivAt y (y' t) t:=imCLM.hasFDerivAt.comp_hasDerivAt t (hf t ht)
    have hv:ContinuousOn v (Ioo 0 1):=((hGd.analyticOnNhd (isOpen_Bx W)).deriv.continuousOn.comp (by fun_prop)
      (fun t ht=>CanonicalIdeal.bx_pt hs ht)).mul continuousOn_const
    have hxc:ContinuousOn x' (Ioo 0 1):=continuous_re.comp_continuousOn hv
    have hyc:ContinuousOn y' (Ioo 0 1):=continuous_im.comp_continuousOn hv
    obtain ⟨u,hu⟩:=q.start s hs
    obtain ⟨z,hz,hLim⟩:=q.fin s hs
    have h0:Tendsto y (𝓝[>] (0:ℝ)) (𝓝 0):=by
      simpa [y,f,G,Complex.div_ofReal_im,Function.comp_def] using (continuous_im.continuousAt.tendsto.comp hu).div_const h
    have h1:Tendsto y (𝓝[<] (1:ℝ)) (𝓝 1):=by
      simpa [y,f,G,Complex.div_ofReal_im,Function.comp_def,hh.ne'] using (continuous_im.continuousAt.tendsto.comp hLim).div_const h
    have hx1:Tendsto x (𝓝[<] (1:ℝ)) (𝓝 (z/h)):=by
      simpa [x,f,G,Complex.div_ofReal_re,Function.comp_def] using (continuous_re.continuousAt.tendsto.comp hLim).div_const h
    have hzC:z/h∈C:=⟨div_le_div_of_nonneg_right hz.1.le hh.le,div_le_div_of_nonneg_right hz.2.le hh.le⟩
    have h2:Tendsto (fun t=>infDist (x t) C) (𝓝[<] (1:ℝ)) (𝓝 0):=by
      simpa [Function.comp_def,infDist_zero_of_mem hzC] using (continuous_infDist_pt C).continuousAt.tendsto.comp hx1
    let A:Set ℝ:=Ioo 0 1∩{t|infDist (x t) C≤1}
    have hA:A=(fun t:ℝ=>(s:ℂ)+t*I) ⁻¹' E:=by
      ext t
      change ((t∈Ioo 0 1)∧infDist (x t) C≤1)↔(((s:ℂ)+t*I)∈D∧infDist (G ((s:ℂ)+t*I)).re C≤1)
      have hB:((s:ℂ)+t*I)∈D↔t∈Ioo 0 1:=by
        change (s:ℂ)+t*I∈Ioo 0 W ×ℂ Ioo 0 1↔t∈Ioo 0 1
        change (((s:ℂ)+t*I).re∈Ioo 0 W∧((s:ℂ)+t*I).im∈Ioo 0 1)↔t∈Ioo 0 1
        simp [hs]
      rw [hB]
    have hAm:MeasurableSet A:=by rw [hA];exact hE.preimage (by fun_prop)
    have hPt(t:ℝ)(ht:t∈A):ENNReal.ofReal (Real.sqrt (x' t^2+y' t^2))=
      E.indicator (fun w=>ENNReal.ofReal ‖deriv G w‖) ((s:ℂ)+t*I):=by
      have hMem:((s:ℂ)+t*I)∈E:=by have ht':t∈(fun t:ℝ=>(s:ℂ)+t*I) ⁻¹' E:=hA ▸ ht;exact ht'
      rw [indicator_of_mem hMem]
      congr 1
      have hNorm:Real.sqrt (x' t^2+y' t^2)=‖v t‖:=by
        rw [Complex.norm_def,Complex.normSq_apply]
        simp [x',y',pow_two]
      rw [hNorm,norm_mul,norm_I,mul_one]
    calc 1≤∫⁻t in A,ENNReal.ofReal (Real.sqrt (x' t^2+y' t^2)):=
        end_length hx hy hxc hyc h0 h1 h2
      _=∫⁻t in A,E.indicator (fun w=>ENNReal.ofReal ‖deriv G w‖) ((s:ℂ)+t*I):=setLIntegral_congr_fun hAm hPt
      _≤_:=setLIntegral_le_lintegral _ _
  have hW:ENNReal.ofReal W≤∫⁻z in E,ENNReal.ofReal ‖deriv G z‖:=by
    rw [←lintegral_indicator hE,lint_prod ((measurable_deriv G).norm.ennreal_ofReal.indicator hE)]
    calc ENNReal.ofReal W=∫⁻s in Ioo 0 W,(1:ℝ≥0∞):=by rw [lintegral_const,one_mul,Measure.restrict_apply_univ,Real.volume_Ioo,sub_zero]
      _≤∫⁻s in Ioo 0 W,∫⁻t:ℝ,E.indicator (fun z=>ENNReal.ofReal ‖deriv G z‖) ((s:ℂ)+t*I):=
        setLIntegral_mono' measurableSet_Ioo hLine
      _≤_:=setLIntegral_le_lintegral _ _
  have hAreaE:volume E≤ENNReal.ofReal W:=(measure_mono hEd).trans_eq (by change volume (Ioo 0 W ×ℂ Ioo 0 1)=ENNReal.ofReal W;rw [vol_Bx'];simp)
  have hCbound(x:ℝ)(hx:infDist x C≤1):x∈Icc (a/h-1) (b/h+1):=by
    constructor
    · by_contra! hn
      have hl:a/h-x≤ infDist x C:=(le_infDist hC).2 (fun z hz=>by rw [Real.dist_eq,abs_of_nonpos (by linarith [hz.1])];linarith [hz.1])
      linarith
    · by_contra! hn
      have hr:x-b/h≤ infDist x C:=(le_infDist hC).2 (fun z hz=>by rw [Real.dist_eq,abs_of_nonneg (by linarith [hz.2])];linarith [hz.2])
      linarith
  have hAreaG:volume (G '' E)≤ENNReal.ofReal ((b-a)/h+2):=by
    refine (measure_mono (t:=Icc (a/h-1) (b/h+1) ×ℂ Ioo 0 1) (by
      rintro _ ⟨z,hz,rfl⟩;exact ⟨hCbound _ hz.2,hGm hz.1⟩)).trans_eq ?_
    rw [strip_vol measurableSet_Icc,Real.volume_Icc,ENNReal.ofReal_one,mul_one]
    congr 1;ring
  have hFinal:(ENNReal.ofReal W)^2≤ENNReal.ofReal W*ENNReal.ofReal ((b-a)/h+2):=
    (pow_le_pow_left' hW 2).trans ((LA (isOpen_Bx W) hGd hGi hE hEd).trans (mul_le_mul' hAreaE hAreaG))
  have hPos:0≤W*((b-a)/h+2):=mul_nonneg q.pos.le (by linarith [div_pos (sub_pos.2 hab) hh])
  rw [←ENNReal.ofReal_pow q.pos.le,←ENNReal.ofReal_mul q.pos.le,ENNReal.ofReal_le_ofReal_iff hPos] at hFinal
  exact le_of_mul_le_mul_left (by simpa [pow_two] using hFinal) q.pos

/-- Exact canonical trimmed weight upper bound by the true ideal J
length, now available for every actual oriented selected class. -/
theorem actual_canonical_weight_le_ideal {ι:Type}{Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    (H:Sys Y N P h)(a:Arc P h)(R:Rec a):a.wid-2≤a.ell:=by
  have h:=actual_ideal_rectangle_width_upper R.q (H.pos _) R.lt
  rw [R.wid] ; rw [Arc.ell,R.J_eq,Real.volume_Ioo,ENNReal.toReal_ofReal (sub_nonneg.2 R.lt.le)]
  linarith

end GeneralMultibrot.ActualPrimitiveIdealWidthUpper
end

/- The exact +1 budget for replacing the true open ideal intervals
by compact subintervals before taking a finite physical cutoff.
Reflection of real coordinates is necessary for the positively
oriented annular exponential; it does not change length or the
integer-turn disjointness. No uniform lower bound on interval
length is assumed. -/
section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped ENNReal
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalPeriodicGapArea GeneralMultibrot.CanonicalActualGapMetric
open GeneralMultibrot.PrimitiveActualEndMetric
namespace GeneralMultibrot.ActualPrimitiveCompactGapIntervals
set_option maxHeartbeats 2400000

/-- Compact interval choices can spend at most one unit of
NORMALIZED peripheral width. Their reflected translates remain
exactly disjoint, and the true annular residual density retains
its correctly scaled area bound. -/
theorem actual_compact_gap_metric {κ:Type}[Fintype κ]{lo hi X:κ→ℝ}{k:ℝ}(hk:0<k)
    (hlt:∀i,lo i<hi i)(hWeight:∀i,X i≤(hi i-lo i)/k)
    (hDis:∀i j,∀n:ℤ,(i≠j∨n≠0)→Disjoint (Ioo (lo i) (hi i)) (Ioo (lo j+n) (hi j+n))):
    ∃l r:κ→ℝ,(∀i,lo i<l i∧l i<r i∧r i<hi i)∧
      let C:=(·/k) '' Cm (fun i=> -r i) (fun i=> -l i)
      (∀x:ℝ,∀n:ℤ,infDist (x+(1/k)*(n:ℝ)) C≤1↔infDist x C≤1)∧
      (∫⁻w,(density (1/k) {x|infDist x C≤1} w)^2)≤
        ENNReal.ofReal (1/k-(∑i,X i)+2*Fintype.card κ+1):=by
  let m:ℝ:=Fintype.card κ
  have hm:0≤m:=by dsimp [m];positivity
  let b:=k/(4*(m+1))
  have hb:0<b:=div_pos hk (by positivity)
  let δ:κ→ℝ:=fun i=>min ((hi i-lo i)/4) b
  have hδ(i:κ):0<δ i:=lt_min (div_pos (sub_pos.2 (hlt i)) (by norm_num)) hb
  let l:κ→ℝ:=fun i=>lo i+δ i
  let r:κ→ℝ:=fun i=>hi i-δ i
  have hLR(i:κ):lo i<l i∧l i<r i∧r i<hi i:=by
    have h1:=hδ i
    have h2:δ i≤(hi i-lo i)/4:=min_le_left _ _
    have h3:=hlt i
    dsimp [l,r]
    constructor
    · linarith
    constructor <;> linarith
  have hShLaw:∀i j,∀n:ℤ,(i≠j∨n≠0)→Disjoint (Ioo (-r i) (-l i)) (Ioo (-r j+n) (-l j+n)):=by
    intro i j n hDiff
    apply disjoint_left.2
    intro x hx hy
    have hDiff':i≠j∨-n≠0:=hDiff.imp_right (fun h=>neg_ne_zero.2 h)
    have hXi:-x∈Ioo (lo i) (hi i):=⟨by linarith [hx.2,(hLR i).1],by linarith [hx.1,(hLR i).2.2]⟩
    have hXj:-x∈Ioo (lo j+(-n:ℤ)) (hi j+(-n:ℤ)):=by
      push_cast;exact ⟨by linarith [hy.2,(hLR j).1],by linarith [hy.1,(hLR j).2.2]⟩
    exact disjoint_left.1 (hDis i j (-n) hDiff') hXi hXj
  have hDsum:(∑i,δ i)≤m*b:=by
    calc
      (∑i,δ i)≤∑_i:κ,b:=Finset.sum_le_sum (fun i _=>min_le_right _ _)
      _=m*b:=by simp [m,nsmul_eq_mul]
  have hLost:2*(∑i,δ i)≤k:=by
    have h1:2*m*b≤k:=by dsimp [b];rw [←mul_div_assoc,div_le_iff₀ (by positivity)];nlinarith [mul_nonneg hk.le hm]
    linarith
  have hSum:∑i,X i≤(∑i,((-l i)-(-r i)))/k+1:=by
    calc
      ∑i,X i≤∑i,(hi i-lo i)/k:=Finset.sum_le_sum (fun i _=>hWeight i)
      _=(∑i,((-l i)-(-r i)))/k+(2*(∑i,δ i))/k:=by
        rw [←Finset.sum_div,←add_div]
        congr 1
        rw [Finset.mul_sum,←Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i hi'
        dsimp [l,r];ring
      _≤_:=add_le_add_right ((div_le_one hk).2 hLost) _
  have hData:=actual_gap_metric_energy (lo:=fun i=> -r i) (hi:=fun i=> -l i)
    (fun i=>neg_lt_neg (hLR i).2.1) hShLaw hk
  refine ⟨l,r,hLR,hData.2.1,hData.2.2.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  linarith

end GeneralMultibrot.ActualPrimitiveCompactGapIntervals
end
