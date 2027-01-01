/- Reverse all genuine sewn lower-upper proper marked paths into
the embedded small PL domain, without any assumption that the
original sewn projection is globally injective. Both physical
endpoint lifts are taken independently in the small domain and
then identify one true nontrivial oriented transition. -/
module
public import GeneralMultibrot.ActualALEmbeddedOpenLift
public import GeneralMultibrot.CanonicalActualIntrinsicPathImage
public import GeneralMultibrot.CanonicalActualALClassType
public import GeneralMultibrot.CanonicalCrossSurfaceNoncollapse
@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualALEmbeddedOpenLift
open GeneralMultibrot.CanonicalActualIntrinsicPathImage
noncomputable section
namespace GeneralMultibrot.ActualALReflectEmbeddedFar
set_option maxHeartbeats 2600000

theorem actual_reflect_embedded_far {ι:Type*}{X Y:Set ℂ}{N N':ι→Filter ℂ}
    {P Q:ι→ℂ→ℂ}{h k:ι→ℝ}{J:ℂ→ℂ}(hX:IsOpen X)
    (H:Sys X N P h)(K:Sys Y N' Q k)
    (E:∀i,EndTransport (P i) (Q i) J (h i) (k i))
    (hJi:InjOn J X)(hTi:∀i,InjOn (E i).T (S (h i)))
    (γ δ:C(I,ℂ))(hγ:∀t∈Ioo (0:I) 1,γ t∈X)(hδ:∀t∈Ioo (0:I) 1,J (γ t)=δ t)
    (b:Arc Q k)(β:ProperIdealPath (k b.e) 0 (k b.e) univ univ)
    (hβ:∀t∈Ioo (0:I) 1,Q b.e (β.path t)=δ t)
    {x y:ℝ}(hx:(E b.e).k x=(β.path 0).re)
    (hy:Tendsto b.T (𝓝[S (k b.e)] (β.path 1)) (𝓝[S (k b.f)] ((E b.f).k y:ℂ))):
    ∃a:Arc P h,a.e=b.e∧a.f=b.f∧
      (∀z∈S (h b.e),b.T ((E b.e).T z)=(E b.f).T (a.T z))∧
      ∃α:ProperIdealPath (h b.e) 0 (h b.e) univ univ,
        α.path 0=(x:ℂ)∧(∀t∈Ioo (0:I) 1,P b.e (α.path t)=γ t)∧
        Tendsto a.T (𝓝[S (h b.e)] (α.path 1)) (𝓝[S (h b.f)] (y:ℂ)):=by
  let γ₀:Path (γ 0) (γ 1):=⟨γ,rfl,rfl⟩
  let g:ℝ→ℂ:=γ₀.extend
  let v:ℝ→ℂ:=(actualProperPath β).extend
  have hg:Continuous g:=γ₀.continuous_extend
  have hv:Continuous v:=(actualProperPath β).continuous_extend
  have hgm:MapsTo g (Ioo 0 1) X:=by
    intro t ht;dsimp[g];rw[Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩];exact hγ _ ht
  have hvm:MapsTo v (Ioo 0 1) (S (k b.e)):=by
    intro t ht;dsimp[v];rw[Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩];exact β.interior _ ht
  have hp(t:ℝ)(ht:t∈Ioo 0 1):Q b.e (v t)=J (g t):=by
    dsimp[v,g];rw[Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩,Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩]
    exact (hβ _ ht).trans (hδ _ ht).symm
  have hvl:Tendsto v (𝓝[>] 0) (𝓝[S (k b.e)] ((E b.e).k x:ℂ)):=by
    rw[hx];exact actual_proper_lower_start_limit β
  obtain ⟨ζ,hζc,hζm,hζp,hζT,hζ0⟩:=actual_embedded_open_lift hX (H.af b.e) (K.af b.e) (E b.e)
    hJi (hTi _) hg.continuousOn hv.continuousOn hgm hvm hp (Ioo_mem_nhdsGT one_pos) hvl
  have hν:Tendsto (b.T∘v) (𝓝[<] (1:ℝ)) (𝓝[S (k b.f)] ((E b.f).k y:ℂ)):=
    hy.comp (GeneralMultibrot.CanonicalActualALClassType.actual_AL_terminal_strip_limit β)
  obtain ⟨η,hηc,hηm,hηp,hηT,hη1⟩:=actual_embedded_open_lift hX (H.af b.f) (K.af b.f) (E b.f)
    hJi (hTi _) hg.continuousOn (b.L.d.continuousOn.comp hv.continuousOn hvm) hgm
    (b.L.m.comp hvm) (fun t ht=>(b.L.c _ (hvm ht)).trans (hp t ht))
    (Ioo_mem_nhdsLT one_pos) hν
  let t₀:ℝ:=1/2
  have ht₀:t₀∈Ioo (0:ℝ) 1:=by norm_num[t₀]
  obtain ⟨T,R,L,h0⟩:=(H.af b.e).exists_lift (H.af b.f) (hζm ht₀) (hηm ht₀)
      ((hζp _ ht₀).trans (hηp _ ht₀).symm)
  have hTR:∀t∈Ioo (0:ℝ) 1,T (ζ t)=η t:=(H.af b.f).uniq isPreconnected_Ioo
    (L.d.continuousOn.comp hζc hζm) hηc (L.m.comp hζm)
    (fun t ht=>by rw[L.c _ (hζm ht),hζp _ ht,hηp _ ht]) ht₀ h0
  have hSq:∀z∈S (h b.e),b.T ((E b.e).T z)=(E b.f).T (T z):=(K.af b.f).uniq
    (GeneralMultibrot.CanonicalStripAutomorphism.convex_S _).isPreconnected
    (b.L.d.continuousOn.comp (E b.e).d.continuousOn (E b.e).m)
    ((E b.f).d.continuousOn.comp L.d.continuousOn L.m) (b.L.m.comp (E b.e).m)
    (fun z hz=>by rw[b.L.c _ ((E b.e).m hz),(E b.e).c _ hz,(E b.f).c _ (L.m hz),L.c _ hz])
    (hζm ht₀) (by rw[hζT _ ht₀,h0,hηT _ ht₀];rfl)
  have hNt:Nt (h b.e) (h b.f) T:=by
    rcases H.dich L with hN|⟨he,j,hJ⟩
    · exact hN
    · exfalso
      rcases b with ⟨i,l,B,B',Lb,Nb⟩
      change i=l at he
      subst l
      have hS:∀z∈S (k i),B z=z+j:=(K.af i).uniq
        (GeneralMultibrot.CanonicalStripAutomorphism.convex_S _).isPreconnected Lb.d.continuousOn
        (continuous_id.add continuous_const).continuousOn Lb.m
        (fun z hz=>(Lb.c _ hz).trans ((K.af i).per hz j).symm)
        ((E i).m (hζm ht₀)) (by
          have he:=hSq (ζ t₀) (hζm ht₀)
          change B ((E i).T (ζ t₀))=(E i).T (T (ζ t₀)) at he
          rw[he,hJ _ (hζm ht₀), (E i).int_period (hζm ht₀) j])
      let z:ℂ:=(k i/4:ℝ)*Complex.I
      have hz:z∈S (k i/2):=by have hh:=K.pos i;change 0<z.im∧z.im<k i/2;simp[z];constructor <;> linarith
      exact Nb z hz (by rw[hS _ (half_sub (K.pos i) hz)];exact CanonicalIdeal.add_mem hz j)
  let a:Arc P h:=⟨b.e,b.f,T,R,L,hNt⟩
  obtain ⟨r,_,_,_,hr,hInv⟩:=actual_far_boundary_both H a
  have hζLast:Tendsto ζ (𝓝[<] (1:ℝ)) (𝓝 ((r y:ℂ)+h b.e*Complex.I)):=by
    apply (((hr y).mono_right nhdsWithin_le_nhds).comp hη1).congr'
    filter_upwards [Ioo_mem_nhdsLT one_pos] with t ht
    change R (η t)=ζ t
    rw[←hTR t ht,L.l _ (hζm ht)]
  let p:=Path.ofContinuousOnIoo one_pos hζc (hζ0.mono_right nhdsWithin_le_nhds) hζLast
  have hpOpen(t:I)(ht:t∈Ioo (0:I) 1):p t=ζ t:=by
    simpa[p,AffineMap.lineMap_apply_ring] using Path.ofContinuousOnIoo_apply_of_mem_Ioo one_pos hζc
      (hζ0.mono_right nhdsWithin_le_nhds) hζLast ht
  let α:ProperIdealPath (h b.e) 0 (h b.e) univ univ:=
    ⟨p.toContinuousMap,fun t ht=>by change p t∈S (h b.e);rw[hpOpen t ht];exact hζm ht,
      ⟨mem_univ _,by change (p 0).im=0;rw[p.source];simp⟩,⟨mem_univ _,by change (p 1).im=h b.e;rw[p.target];simp⟩⟩
  refine ⟨a,rfl,rfl,hSq,α,p.source,?_,?_⟩
  · intro t ht;change P b.e (p t)=γ t;rw[hpOpen t ht,hζp _ ht];dsimp[g];rw[Path.extend_apply _ t.2];rfl
  · change Tendsto T (𝓝[S (h b.e)] (p 1)) (𝓝[S (h b.f)] (y:ℂ))
    rw[p.target]
    exact hInv y

end GeneralMultibrot.ActualALReflectEmbeddedFar
