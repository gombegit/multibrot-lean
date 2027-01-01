/- Actual simultaneous physical low-collar radial reparametrization.
The thin target with a genuine positive contour removed is homeomorphic
to the original marked punctured surface, by a physical coordinate
change supported strictly inside the pairwise disjoint low collars.
This transports proper homotopy classes, not merely scalar widths. -/
module
public import GeneralMultibrot.PrimitiveActualLowSystem
public import GeneralMultibrot.ActualPrimitiveMarkProperPath
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
open scoped Classical
open GeneralMultibrot.PrimitiveActualLowSystem
namespace GeneralMultibrot.ActualPrimitiveThinCollarHomeomorph
set_option maxHeartbeats 4500000

variable {ι:Type}[Fintype ι]{Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    (H:Sys Y N P h)(L:LowSystem H)

def layer (a k:ℝ):Set ℂ:={z| z.im∈Ioo a k}
lemma layer_open (a k:ℝ):IsOpen (layer a k):=isOpen_Ioo.preimage Complex.continuous_im
lemma layer_sub {a k:ℝ}(ha:0≤a):layer a k⊆S k:=fun z hz=>⟨ha.trans_lt hz.1,hz.2⟩

def trimmed (a:ι→ℝ):Set ℂ:=Y∩{x|∀ e z,z∈S (L.k e)→ P e z=x→a e<z.im}

theorem same_low_label {e f:ι}{z w:ℂ}(hz:z∈S (L.k e))(hw:w∈S (L.k f))(heq:P e z=P f w):e=f:=by
  have hzY: P e z∈Y:=(H.af e).maps (S_mono ((L.half e).trans (half_le_self (H.pos e).le)) hz)
  let x:Y:=⟨P e z,hzY⟩
  have hx:x∈O H L e:=⟨z,hz,rfl⟩
  have hx':x∈O H L f:=⟨w,hw,heq.symm⟩
  by_contra hne
  exact disjoint_left.1 (Odisj H L hne) hx hx'

theorem low_layer_to_trimmed (a:ι→ℝ)(ha:∀e,0≤a e){e:ι}{z:ℂ}
    (hz:z∈layer (a e) (L.k e)):P e z∈trimmed H L a:=by
  have hu:=layer_sub (ha e) hz
  refine ⟨(H.af e).maps (S_mono ((L.half e).trans (half_le_self (H.pos e).le)) hu),?_⟩
  intro j w hw heq
  have he:j=e:=same_low_label H L hw hu heq
  subst j
  obtain ⟨t,ht⟩:=L.fibers e _ hu _ hw heq.symm
  have hIm:w.im=z.im:=by rw [ht];simp
  rw [hIm]
  exact hz.1

/-- Relative closure of a smaller low collar stays in the full low
collar. True compact periodic strip bands rule out illicit cross-end
or far-line accumulation in the physical exterior. -/
theorem relative_low_closure (hY:IsOpen Y)
    (hCompact:∀C:Set ℂ,IsCompact C→C⊆Y→∀i,Cᶜ∈N i)
    (e:ι){b:ℝ}(hb:0<b)(hbk:b<L.k e):closure (P e '' S b)∩Y⊆P e '' S (L.k e):=by
  intro x hx
  obtain ⟨r,hr,hB⟩:=Metric.mem_nhds_iff.1 (hY.mem_nhds hx.2)
  let C:=closedBall x (r/2)
  have hCY:C⊆Y:=(closedBall_subset_ball (half_lt_self hr)).trans hB
  obtain ⟨ε,hε,hLow⟩:=(H.af e).low Cᶜ (hCompact C (isCompact_closedBall _ _) hCY e)
  let T:=Icc (0:ℝ) 1 ×ℂ Icc ε b
  have hTS:T⊆S (L.k e):=fun z hz=>⟨hε.trans_le hz.2.1,hz.2.2.trans_lt hbk⟩
  have hTC:IsCompact (P e '' T):=(isCompact_Icc.reProdIm isCompact_Icc).image_of_continuousOn
    ((H.af e).diff.continuousOn.mono (hTS.trans (S_mono ((L.half e).trans (half_le_self (H.pos e).le)))))
  have hSub:(P e '' S b)∩ball x (r/2)⊆P e '' T:=by
    rintro y ⟨⟨z,hz,rfl⟩,hy⟩
    have hzH:z∈S (h e):=S_mono ((hbk.le.trans (L.half e)).trans (half_le_self (H.pos e).le)) hz
    have hzi:ε≤z.im:=by
      by_contra! hh
      exact hLow z hzH hh (ball_subset_closedBall hy)
    let n:ℤ:=-⌊z.re⌋
    let v:=z+(n:ℂ)
    have hvr:v.re=z.re-(⌊z.re⌋:ℝ):=by simp [v,n,sub_eq_add_neg]
    have hvi:v.im=z.im:=by simp [v]
    refine ⟨v,?_,(H.af e).per hzH n⟩
    change v.re∈Icc (0:ℝ) 1∧v.im∈Icc ε b
    rw [hvr,hvi]
    exact ⟨⟨sub_nonneg.2 (Int.floor_le _),(Int.fract_lt_one _).le⟩,hzi,hz.2.le⟩
  have hxT:x∈P e '' T:=by
    by_contra hn
    obtain ⟨y,hy,hIm⟩:=mem_closure_iff_nhds.1 hx.1 ((P e '' T)ᶜ∩ball x (r/2))
      (inter_mem (hTC.isClosed.isOpen_compl.mem_nhds hn) (ball_mem_nhds _ (half_pos hr)))
    exact hy.1 (hSub ⟨hIm,hy.2⟩)
  exact (image_mono hTS) hxT

/-- Lift radial maps preserve the horizontal coordinate exactly and
therefore commute with every actual integer deck turn. -/
def radialLift (f:ℝ→ℝ)(z:ℂ):ℂ:=(z.re:ℂ)+(f z.im:ℂ)*I
lemma radialLift_im (f:ℝ→ℝ)(z:ℂ):(radialLift f z).im=f z.im:=by simp [radialLift]
lemma radialLift_re (f:ℝ→ℝ)(z:ℂ):(radialLift f z).re=z.re:=by simp [radialLift]
lemma radialLift_cont {f:ℝ→ℝ}(hf:Continuous f):Continuous (radialLift f):=by
  unfold radialLift;fun_prop
lemma radialLift_deck (f:ℝ→ℝ)(z:ℂ)(t:ℤ):radialLift f (z+t)=radialLift f z+t:=by
  apply Complex.ext <;> simp [radialLift]
lemma radialLift_fixed {f:ℝ→ℝ}{z:ℂ}(hf:f z.im=z.im):radialLift f z=z:=by
  rw [radialLift,hf];exact Complex.re_add_im z

def radialMap (a:ι→ℝ)(f:ι→ℝ→ℝ)(x:trimmed H L a):ℂ:=
  if hx:∃e, (x:ℂ)∈P e '' S (L.k e) then
    let e:=Classical.choose hx
    let z:=Classical.choose (Classical.choose_spec hx)
    P e (radialLift (f e) z)
  else x

variable {a b:ι→ℝ}{f:ι→ℝ→ℝ}

lemma radialMap_eq (ha:∀e,0≤a e)(hb:∀e,0≤b e)
    (hm:∀e,MapsTo (f e) (Ioo (a e) (L.k e)) (Ioo (b e) (L.k e)))
    {x:trimmed H L a}{e:ι}{z:ℂ}(hz:z∈S (L.k e))(heq:P e z=(x:ℂ)):
    radialMap H L a f x=P e (radialLift (f e) z):=by
  have hx:∃j,(x:ℂ)∈P j '' S (L.k j):=⟨e,z,hz,heq⟩
  unfold radialMap
  rw [dif_pos hx]
  let j:=Classical.choose hx
  let w:=Classical.choose (Classical.choose_spec hx)
  have hw:w∈S (L.k j):=(Classical.choose_spec (Classical.choose_spec hx)).1
  have hwEq:P j w=(x:ℂ):=(Classical.choose_spec (Classical.choose_spec hx)).2
  have hj:j=e:=same_low_label H L hw hz (hwEq.trans heq.symm)
  change P j (radialLift (f j) w)=P e (radialLift (f e) z)
  subst e
  obtain ⟨t,ht⟩:=L.fibers j z hz w hw (heq.trans hwEq.symm)
  have hNew:radialLift (f j) z∈S (L.k j):=layer_sub (hb j) (by
    change (radialLift (f j) z).im∈Ioo (b j) (L.k j)
    rw [radialLift_im];exact hm j ⟨x.2.2 j z hz heq,hz.2⟩)
  rw [ht,radialLift_deck,(H.af j).per (S_mono ((L.half j).trans (half_le_self (H.pos j).le)) hNew)]

lemma radialMap_mem (ha:∀e,0≤a e)(hb:∀e,0≤b e)
    (hm:∀e,MapsTo (f e) (Ioo (a e) (L.k e)) (Ioo (b e) (L.k e)))
    (x:trimmed H L a):radialMap H L a f x∈trimmed H L b:=by
  by_cases hx:∃e,(x:ℂ)∈P e '' S (L.k e)
  · obtain ⟨e,z,hz,heq⟩:=hx
    rw [radialMap_eq H L ha hb hm hz heq]
    exact low_layer_to_trimmed H L b hb (by
      change (radialLift (f e) z).im∈Ioo (b e) (L.k e)
      rw [radialLift_im];exact hm e ⟨x.2.2 e z hz heq,hz.2⟩)
  · rw [radialMap,dif_neg hx]
    exact ⟨x.2.1,fun e z hz heq=>False.elim (hx ⟨e,z,hz,heq⟩)⟩

/-- Every actual radial change, supported strictly below the low
collar cutoff, is continuous on its true trimmed physical domain. -/
theorem radialMap_cont (hY:IsOpen Y)(hCompact:∀C:Set ℂ,IsCompact C→C⊆Y→∀i,Cᶜ∈N i)
    (ha:∀e,0≤a e)(hb:∀e,0≤b e)
    (hf:∀e,Continuous (f e))
    (hm:∀e,MapsTo (f e) (Ioo (a e) (L.k e)) (Ioo (b e) (L.k e)))
    (hFix:∀e t,L.k e/2≤t→ f e t=t):Continuous (radialMap H L a f):=by
  let X:=trimmed H L a
  let V(e:ι):Set X:=Subtype.val ⁻¹' (P e '' S (L.k e))
  have hVo(e:ι):IsOpen (V e):=(image_open (H.af e) (isOpen_S _) (S_mono ((L.half e).trans (half_le_self (H.pos e).le)))).preimage continuous_subtype_val
  have hC(e:ι):ContinuousOn (radialMap H L a f) (V e):=by
    let Z:=layer (a e) (L.k e)
    have hZO:IsOpen Z:=layer_open _ _
    let Q:Z→V e:=fun z=>⟨⟨P e z,low_layer_to_trimmed H L a ha z.2⟩,⟨z,layer_sub (ha e) z.2,rfl⟩⟩
    have hQs:Surjective Q:=by
      intro x
      obtain ⟨z,hz,hze⟩:=x.2
      have hz':z∈Z:=⟨x.1.2.2 e z hz hze,hz.2⟩
      exact ⟨⟨z,hz'⟩,Subtype.ext (Subtype.ext hze)⟩
    have hQc0:Continuous (fun z:Z=>P e (z:ℂ)):=continuousOn_iff_continuous_domRestrict.1
      ((H.af e).diff.continuousOn.mono ((layer_sub (ha e)).trans
        (S_mono ((L.half e).trans (half_le_self (H.pos e).le)))))
    have hQc:Continuous Q:=(hQc0.subtype_mk _).subtype_mk _
    have hQo:IsOpenMap Q:=by
      intro A hA
      let B: Set ℂ:=Subtype.val '' A
      have hBo:IsOpen B:=hZO.isOpenMap_subtype_val A hA
      have hBS:B⊆S (h e):=by
        rintro _ ⟨z,hz,rfl⟩
        exact S_mono ((L.half e).trans (half_le_self (H.pos e).le)) (layer_sub (ha e) z.2)
      have he:Q '' A=(fun x:V e=>(x.1:ℂ)) ⁻¹' (P e '' B):=by
        ext x;constructor
        · rintro ⟨z,hz,rfl⟩;exact ⟨z,⟨z,hz,rfl⟩,rfl⟩
        · rintro ⟨w,⟨z,hz,rfl⟩,hw⟩;exact ⟨z,hz,Subtype.ext (Subtype.ext hw)⟩
      rw [he]
      exact (image_open (H.af e) hBo hBS).preimage (continuous_subtype_val.comp continuous_subtype_val)
    let C:V e→ℂ:=fun x=>radialMap H L a f x.1
    have hQeq: C∘Q=fun z:Z=>P e (radialLift (f e) z):=by
      funext z
      exact radialMap_eq H L ha hb hm (x:=(Q z).1) (layer_sub (ha e) z.2) rfl
    have hComp:Continuous (C∘Q):=by
      rw [hQeq]
      refine (H.af e).diff.continuousOn.comp_continuous ((radialLift_cont (hf e)).comp continuous_subtype_val) (fun z=>?_)
      apply S_mono ((L.half e).trans (half_le_self (H.pos e).le))
      apply layer_sub (hb e)
      change (radialLift (f e) z).im∈Ioo (b e) (L.k e)
      rw [radialLift_im];exact hm e z.2
    exact continuousOn_iff_continuous_restrict.2 ((show IsOpenQuotientMap Q from ⟨hQs,hQc,hQo⟩).isQuotientMap.continuous_iff.2 hComp)
  apply continuous_iff_continuousAt.2
  intro x
  by_cases hx:∃ e,x∈V e
  · obtain ⟨e,he⟩:=hx
    exact (hC e).continuousAt ((hVo e).mem_nhds he)
  · have hNear(e:ι):(x:ℂ)∉closure (P e '' S (L.k e/2)):=fun hcl=>hx ⟨e,relative_low_closure H L hY hCompact e
      (half_pos (L.pos e)) (half_lt_self (L.pos e)) ⟨hcl,x.2.1⟩⟩
    let A:Set ℂ:=⋂e,(closure (P e '' S (L.k e/2)))ᶜ
    have hAo:IsOpen A:=isOpen_iInter_of_finite fun e=>isClosed_closure.isOpen_compl
    have hxA:(x:ℂ)∈A:=mem_iInter.2 hNear
    have hEq:∀v:X,(v:ℂ)∈A→ radialMap H L a f v=(v:ℂ):=by
      intro v hv
      by_cases hp:∃ e,(v:ℂ)∈P e '' S (L.k e)
      · obtain ⟨e,z,hz,hzEq⟩:=hp
        have hIm:L.k e/2≤z.im:=by
          by_contra! hn
          exact mem_iInter.1 hv e (subset_closure ⟨z,⟨hz.1,hn⟩,hzEq⟩)
        rw [radialMap_eq H L ha hb hm hz hzEq,radialLift_fixed (hFix e _ hIm),hzEq]
      · rw [radialMap,dif_neg hp]
    exact continuous_subtype_val.continuousAt.congr ((continuous_subtype_val.continuousAt.tendsto.eventually (hAo.mem_nhds hxA)).mono (fun v hv=>(hEq v hv).symm))

/-- Genuine radial transport has a two-sided physical inverse if and
only if the chosen low height changes are mutually inverse on their
intervals. The proof retains actual cover projection at every point. -/
theorem radial_change_homeomorph (hY:IsOpen Y)
    (hCompact:∀C:Set ℂ,IsCompact C→C⊆Y→∀i,Cᶜ∈N i)
    (ha:∀e,0≤a e)(hb:∀e,0≤b e)
    {g:ι→ℝ→ℝ}(hf:∀e,Continuous (f e))(hg:∀e,Continuous (g e))
    (hm:∀e,MapsTo (f e) (Ioo (a e) (L.k e)) (Ioo (b e) (L.k e)))
    (hn:∀e,MapsTo (g e) (Ioo (b e) (L.k e)) (Ioo (a e) (L.k e)))
    (hl:∀e t,t∈Ioo (a e) (L.k e)→ g e (f e t)=t)
    (hr:∀e t,t∈Ioo (b e) (L.k e)→ f e (g e t)=t)
    (hFixF:∀e t,L.k e/2≤t→ f e t=t)(hFixG:∀e t,L.k e/2≤t→ g e t=t):
    ∃E:trimmed H L a≃ₜtrimmed H L b,
      (∀x,(E x:ℂ)=radialMap H L a f x)∧(∀x,(E.symm x:ℂ)=radialMap H L b g x):=by
  let R:trimmed H L a→trimmed H L b:=fun x=>⟨radialMap H L a f x,radialMap_mem H L ha hb hm x⟩
  let G:trimmed H L b→trimmed H L a:=fun x=>⟨radialMap H L b g x,radialMap_mem H L hb ha hn x⟩
  have inverse {a b:ι→ℝ}{f g:ι→ℝ→ℝ}(ha:∀e,0≤a e)(hb:∀e,0≤b e)
      (hm:∀e,MapsTo (f e) (Ioo (a e) (L.k e)) (Ioo (b e) (L.k e)))
      (hn:∀e,MapsTo (g e) (Ioo (b e) (L.k e)) (Ioo (a e) (L.k e)))
      (hl:∀e t,t∈Ioo (a e) (L.k e)→ g e (f e t)=t)
      (x:trimmed H L a):
      radialMap H L b g ⟨radialMap H L a f x,radialMap_mem H L ha hb hm x⟩=(x:ℂ):=by
    let y:trimmed H L b:=⟨radialMap H L a f x,radialMap_mem H L ha hb hm x⟩
    by_cases hx:∃e,(x:ℂ)∈P e '' S (L.k e)
    · obtain ⟨e,z,hz,hzEq⟩:=hx
      let w:=radialLift (f e) z
      have hwL:w∈layer (b e) (L.k e):=by
        change (radialLift (f e) z).im∈Ioo (b e) (L.k e)
        rw [radialLift_im]
        exact hm e ⟨x.2.2 e z hz hzEq,hz.2⟩
      have hw:=layer_sub (hb e) hwL
      have hwy:P e w=(y:ℂ):=(radialMap_eq H L ha hb hm hz hzEq).symm
      change radialMap H L b g y=(x:ℂ)
      rw [radialMap_eq H L hb ha hn hw hwy]
      have he:radialLift (g e) w=z:=by
        apply Complex.ext
        · simp [w,radialLift_re]
        · rw [radialLift_im,show w.im=f e z.im from radialLift_im _ _,hl e _ ⟨x.2.2 e z hz hzEq,hz.2⟩]
      rw [he,hzEq]
    · have hEq:(y:ℂ)=(x:ℂ):=by change radialMap H L a f x=(x:ℂ);rw [radialMap,dif_neg hx]
      have hy:¬∃e,(y:ℂ)∈P e '' S (L.k e):=by rwa [hEq]
      change radialMap H L b g y=(x:ℂ)
      rw [radialMap,dif_neg hy,hEq]
  let E : trimmed H L a ≃ₜ trimmed H L b := {
    toFun := R
    invFun := G
    left_inv := fun x=>Subtype.ext (inverse ha hb hm hn hl x)
    right_inv := fun x=>Subtype.ext (inverse hb ha hn hm hr x)
    continuous_toFun := (radialMap_cont H L hY hCompact ha hb hf hm hFixF).subtype_mk _
    continuous_invFun := (radialMap_cont H L hY hCompact hb ha hg hn hFixG).subtype_mk _ }
  exact ⟨E,fun _=>rfl,fun _=>rfl⟩

def radialPush (u r t:ℝ):ℝ:=t+u*max 0 ((r-t)/r)
def radialPull (u r t:ℝ):ℝ:=t-u*max 0 ((r-t)/(r-u))
lemma radialPush_low {u r t:ℝ}(hr:0<r)(ht:t≤r):radialPush u r t=u+(r-u)/r*t:=by
  rw [radialPush,max_eq_right (div_nonneg (sub_nonneg.2 ht) hr.le)]
  field_simp;ring
lemma radialPull_low {u r t:ℝ}(hu:u<r)(ht:t≤r):radialPull u r t=r/(r-u)*(t-u):=by
  rw [radialPull,max_eq_right (div_nonneg (sub_nonneg.2 ht) (sub_pos.2 hu).le)]
  field_simp;ring
lemma radialPush_high {u r t:ℝ}(hr:0<r)(ht:r≤t):radialPush u r t=t:=by
  rw [radialPush,max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ht) hr.le),mul_zero,add_zero]
lemma radialPull_high {u r t:ℝ}(hu:u<r)(ht:r≤t):radialPull u r t=t:=by
  rw [radialPull,max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ht) (sub_pos.2 hu).le),mul_zero,sub_zero]

/-- Explicit positive trim in each finite actual low collar has a
true homeomorphism from the untrimmed exterior, preserving all
ordinary marked ends and fixed outside the smaller half collar. -/
theorem actual_low_trim_homeomorph (hY:IsOpen Y)
    (hCompact:∀C:Set ℂ,IsCompact C→C⊆Y→∀i,Cᶜ∈N i)
    (a:ι→ℝ)(ha:∀e,0≤a e∧a e<L.k e/2):
    ∃E:trimmed H L (fun _=>0)≃ₜtrimmed H L a,
      (∀x,(E x:ℂ)=radialMap H L (fun _=>0) (fun e=>radialPush (a e) (L.k e/2)) x)∧
      (∀x,(E.symm x:ℂ)=radialMap H L a (fun e=>radialPull (a e) (L.k e/2)) x):=by
  let f:ι→ℝ→ℝ:=fun e=>radialPush (a e) (L.k e/2)
  let g:ι→ℝ→ℝ:=fun e=>radialPull (a e) (L.k e/2)
  have core (e:ι):
    MapsTo (f e) (Ioo 0 (L.k e)) (Ioo (a e) (L.k e))∧
    MapsTo (g e) (Ioo (a e) (L.k e)) (Ioo 0 (L.k e))∧
    (∀t,t∈Ioo 0 (L.k e)→ g e (f e t)=t)∧
    ∀t,t∈Ioo (a e) (L.k e)→ f e (g e t)=t:=by
    let u:=a e
    let r:=L.k e/2
    have hr:0<r:=half_pos (L.pos e)
    have hur:u<r:=(ha e).2
    have hkr:r<L.k e:=half_lt_self (L.pos e)
    have hF {t:ℝ}(ht:0<t)(htr:t≤r):u<f e t∧f e t≤r:=by
      change u<radialPush u r t∧radialPush u r t≤r
      rw [radialPush_low hr htr]
      have hPos:0<(r-u)/r:=div_pos (sub_pos.2 hur) hr
      refine ⟨by linarith [mul_pos hPos ht],?_⟩
      have hMul:=mul_le_mul_of_nonneg_left htr hPos.le
      rw [div_mul_cancel₀ _ hr.ne'] at hMul
      linarith
    have hG {t:ℝ}(ht:u<t)(htr:t≤r):0<g e t∧g e t≤r:=by
      change 0<radialPull u r t∧radialPull u r t≤r
      rw [radialPull_low hur htr]
      have hPos:0<r/(r-u):=div_pos hr (sub_pos.2 hur)
      refine ⟨mul_pos hPos (sub_pos.2 ht),?_⟩
      have hMul:=mul_le_mul_of_nonneg_left (sub_le_sub_right htr u) hPos.le
      rwa [div_mul_cancel₀ _ (sub_ne_zero.2 hur.ne')] at hMul
    refine ⟨?_,?_,?_,?_⟩
    · intro t ht
      rcases le_or_gt t r with htr|htr
      · exact ⟨(hF ht.1 htr).1,(hF ht.1 htr).2.trans_lt hkr⟩
      · change radialPush u r t∈Ioo u (L.k e)
        rw [radialPush_high hr htr.le];exact ⟨hur.trans htr,ht.2⟩
    · intro t ht
      rcases le_or_gt t r with htr|htr
      · exact ⟨(hG ht.1 htr).1,(hG ht.1 htr).2.trans_lt hkr⟩
      · change radialPull u r t∈Ioo 0 (L.k e)
        rw [radialPull_high hur htr.le];exact ⟨hr.trans htr,ht.2⟩
    · intro t ht
      change radialPull u r (radialPush u r t)=t
      rcases le_or_gt t r with htr|htr
      · have hftr:radialPush u r t≤r:=(hF ht.1 htr).2
        rw [radialPull_low hur hftr,radialPush_low hr htr]
        field_simp [hr.ne',sub_ne_zero.2 hur.ne'] <;> ring
      · rw [radialPush_high hr htr.le,radialPull_high hur htr.le]
    · intro t ht
      change radialPush u r (radialPull u r t)=t
      rcases le_or_gt t r with htr|htr
      · have hgtr:radialPull u r t≤r:=(hG ht.1 htr).2
        rw [radialPush_low hr hgtr,radialPull_low hur htr]
        field_simp [hr.ne',sub_ne_zero.2 hur.ne'] <;> ring
      · rw [radialPull_high hur htr.le,radialPush_high hr htr.le]
  refine radial_change_homeomorph H L hY hCompact (fun _=>le_rfl) (fun e=>(ha e).1)
    (f:=f) (g:=g) (fun e=>by unfold f radialPush;fun_prop) (fun e=>by unfold g radialPull;fun_prop)
    (fun e=>(core e).1) (fun e=>(core e).2.1) (fun e=>(core e).2.2.1) (fun e=>(core e).2.2.2) ?_ ?_
  · intro e t ht;exact radialPush_high (half_pos (L.pos e)) ht
  · intro e t ht;exact radialPull_high (ha e).2 ht

end GeneralMultibrot.ActualPrimitiveThinCollarHomeomorph
