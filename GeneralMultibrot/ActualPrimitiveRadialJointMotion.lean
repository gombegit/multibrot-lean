/- Joint continuous actual physical radial motion in the existing
canonical low annular system. The product quotient is the same actual
open local strip covering times the homotopy parameter, not an
assumed parameter-dependent physical homeomorphism. -/
module
public import GeneralMultibrot.ActualPrimitiveThinCollarHomeomorph
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Classical
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.PrimitiveActualLowSystem GeneralMultibrot.ActualPrimitiveThinCollarHomeomorph
namespace GeneralMultibrot.ActualPrimitiveRadialJointMotion
set_option maxHeartbeats 5600000
variable {ι:Type}[Fintype ι]{Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
variable (H:Sys Y N P h)(L:LowSystem H)
variable {J:Type}[TopologicalSpace J]
variable (a b:ι→ℝ)(f:J→ι→ℝ→ℝ)
def jointMap(z:J×trimmed H L a):ℂ:=radialMap H L a (f z.1) z.2
variable (hY:IsOpen Y)(hCompact:∀C:Set ℂ,IsCompact C→C⊆Y→∀i,Cᶜ∈N i)
variable (ha:∀e,0≤a e)(hb:∀e,0≤b e)
variable (hf:∀e,Continuous (fun z:J×ℝ=>f z.1 e z.2))
variable (hm:∀s e,MapsTo (f s e) (Ioo (a e) (L.k e)) (Ioo (b e) (L.k e)))
variable (hFix:∀s e t,L.k e/2≤t→f s e t=t)
include hY hCompact ha hb hf hm hFix in
theorem actual_radial_joint_cont:Continuous (jointMap H L a f):=by
  let X:=trimmed H L a
  let V(e:ι):Set X:=Subtype.val ⁻¹' (P e '' S (L.k e))
  have hVo(e:ι):IsOpen (V e):=(image_open (H.af e) (isOpen_S _) (S_mono ((L.half e).trans (half_le_self (H.pos e).le)))).preimage continuous_subtype_val
  have hC(e:ι):ContinuousOn (jointMap H L a f) ((univ:Set J)×ˢV e):=by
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
      let B:Set ℂ:=Subtype.val '' A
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
    let C:J×V e→ℂ:=fun z=>radialMap H L a (f z.1) z.2.val
    let T:J×Z→J×V e:=Prod.map id Q
    have hT:IsOpenQuotientMap T:=(IsOpenQuotientMap.id.prodMap (show IsOpenQuotientMap Q from ⟨hQs,hQc,hQo⟩))
    have hQeq:C∘T=fun z:J×Z=>P e (radialLift (f z.1 e) z.2):=by
      funext z
      exact radialMap_eq H L ha hb (hm z.1) (x:=(Q z.2).1) (layer_sub (ha e) z.2.property) rfl
    have hLift:Continuous (fun z:J×Z=>radialLift (f z.1 e) z.2):=by
      change Continuous (fun z:J×Z=>((z.2:ℂ).re:ℂ)+(f z.1 e (z.2:ℂ).im:ℂ)*I)
      have h1:Continuous (fun z:J×Z=>(z.2:ℂ).re):=continuous_re.comp (continuous_subtype_val.comp continuous_snd)
      have h2:Continuous (fun z:J×Z=>f z.1 e (z.2:ℂ).im):=(hf e).comp
        (continuous_fst.prodMk (continuous_im.comp (continuous_subtype_val.comp continuous_snd)))
      fun_prop
    have hComp:Continuous (C∘T):=by
      rw [hQeq]
      refine (H.af e).diff.continuousOn.comp_continuous hLift (fun z=>?_ )
      apply S_mono ((L.half e).trans (half_le_self (H.pos e).le))
      apply layer_sub (hb e)
      change (radialLift (f z.1 e) z.2).im∈Ioo (b e) (L.k e)
      rw [radialLift_im];exact hm z.1 e z.2.property
    have hCC:Continuous C:=hT.isQuotientMap.continuous_iff.2 hComp
    apply continuousOn_iff_continuous_restrict.2
    let lift:↥((univ:Set J)×ˢV e)→J×V e:=fun z=>(z.val.1,⟨z.val.2,z.property.2⟩)
    have hLc:Continuous lift:=((continuous_fst.comp continuous_subtype_val).prodMk
      ((continuous_snd.comp continuous_subtype_val).subtype_mk _))
    exact hCC.comp hLc
  apply continuous_iff_continuousAt.2
  intro z
  by_cases hz:∃e,z.2∈V e
  · obtain ⟨e,he⟩:=hz
    exact (hC e).continuousAt ((isOpen_univ.prod (hVo e)).mem_nhds ⟨mem_univ _,he⟩)
  · have hNear(e:ι):(z.2:ℂ)∉closure (P e '' S (L.k e/2)):=fun hcl=>hz ⟨e,relative_low_closure H L hY hCompact e
      (half_pos (L.pos e)) (half_lt_self (L.pos e)) ⟨hcl,z.2.2.1⟩⟩
    let A:Set ℂ:=⋂e,(closure (P e '' S (L.k e/2)))ᶜ
    have hAo:IsOpen A:=isOpen_iInter_of_finite fun e=>isClosed_closure.isOpen_compl
    have hzA:(z.2:ℂ)∈A:=mem_iInter.2 hNear
    have hEq:∀v:J×X,(v.2:ℂ)∈A→ jointMap H L a f v=(v.2:ℂ):=by
      intro v hv
      change radialMap H L a (f v.1) v.2=(v.2:ℂ)
      by_cases hp:∃e,(v.2:ℂ)∈P e '' S (L.k e)
      · obtain ⟨e,w,hw,hwe⟩:=hp
        have hIm:L.k e/2≤w.im:=by
          by_contra! hn
          exact mem_iInter.1 hv e (subset_closure ⟨w,⟨hw.1,hn⟩,hwe⟩)
        rw [radialMap_eq H L ha hb (hm v.1) hw hwe,radialLift_fixed (hFix v.1 e _ hIm),hwe]
      · rw [radialMap,dif_neg hp]
    have hc:Continuous (fun z:J×X=>(z.2:ℂ)):=continuous_subtype_val.comp continuous_snd
    exact hc.continuousAt.congr ((hc.continuousAt.tendsto.eventually (hAo.mem_nhds hzA)).mono (fun v hv=>(hEq v hv).symm))
end GeneralMultibrot.ActualPrimitiveRadialJointMotion
#print axioms GeneralMultibrot.ActualPrimitiveRadialJointMotion.actual_radial_joint_cont
