/- A genuine injective marked universal-strip inclusion has a true
inverse on every sufficiently small positive neighborhood of every
chosen lower real mark. Its proof uses actual Schwarz reflection and
the local open mapping principle, no global surjectivity onto the
larger surface's universal strip. -/
module
public import GeneralMultibrot.ActualDLEmbeddedEndTransport

@[expose] public section
open Set Filter Topology Complex Function
open GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.ActualDLRealAttachment
noncomputable section
namespace GeneralMultibrot.ActualALEndTransportInverseGerm
set_option maxHeartbeats 2100000

theorem actual_end_transport_inverse_germ {P Q J:ℂ→ℂ}{h k:ℝ}
    (hh:0<h)(E:EndTransport P Q J h k)(hInj:InjOn E.T (S h))(x:ℝ):
    (∀ᶠ z in 𝓝[S k] (E.k x:ℂ),z∈E.T '' S h)∧
    Tendsto (invFunOn E.T (S h)) (𝓝[S k] (E.k x:ℂ)) (𝓝 (x:ℂ)):=by
  let I₀:=invFunOn E.T (S h)
  let r₀:=h/2
  have hr₀:0<r₀:=half_pos hh
  have hr₀':r₀<h:=half_lt_self hh
  have hm:lowBox (x-2) (x+2) r₀⊆S h:=fun z hz=>⟨hz.2.1,hz.2.2.trans hr₀'⟩
  have hFlow:∀ε>0,∃δ>0,∀z∈lowBox (x-2) (x+2) r₀,z.im<δ→(E.T z).im<ε:=by
    intro ε hε
    have hLow:∀y∈Icc (x-2) (x+2),∀ᶠ z in 𝓝[S h] (y:ℂ),E.T z∈{w:ℂ|w.im<ε}:=by
      intro y hy
      exact (E.low y).eventually ((isOpen_lt continuous_im continuous_const).mem_nhds (by simpa using hε))
    obtain ⟨δ,hδ,hD⟩:=actual_uniform_low_rectangle hLow
    exact ⟨δ,hδ,fun z hz hzδ=>hD z (hm hz) ⟨⟨hz.1.1.le,hz.1.2.le⟩,hz.2.1,hzδ⟩⟩
  obtain ⟨r,hr,hrh,G,Gd,Ge,G0,Gneg,Gpos⟩:=actual_horizontal_local_reflection hr₀
    (show x-2<x-1 by linarith) (show x-1<x+1 by linarith) (show x+1<x+2 by linarith)
    (E.d.mono hm) (fun z hz=>(E.m (hm hz)).1) hFlow
  have hX:x∈Ioo (x-1) (x+1):=⟨by linarith,by linarith⟩
  have hR:r<h:=hrh.trans hr₀'
  have he:=actual_reflected_inverse_side_limit hr hR Gd Ge G0 Gneg Gpos
    (H:=E.T) (J:=I₀) (k:=k)
    (fun z hz=>hInj.leftInvOn_invFunOn ⟨hz.2.1,hz.2.2.trans hR⟩) hX
  have hEq:(E.k x:ℂ)=((G (x:ℂ)).re:ℂ):=tendsto_nhds_unique
    ((E.low x).comp (actual_lower_strip_radial_tendsto hh x))
    (he.1.comp (actual_lower_strip_radial_tendsto hh x))
  refine ⟨?_,by simpa only[hEq] using he.2⟩
  let V:=reflBox (x-1) (x+1) r
  have hVo:IsOpen V:=reflBox_open _ _ _
  have hxV:(x:ℂ)∈V:=⟨by simpa using hX,by simp[hr]⟩
  have heG:G (x:ℂ)=(E.k x:ℂ):=by
    rw[hEq];apply Complex.ext <;> simp[G0 x hX]
  have hMap:𝓝 (G (x:ℂ))≤map G (𝓝 (x:ℂ)):=by
    apply ((Gd.analyticAt (hVo.mem_nhds hxV)).eventually_constant_or_nhds_le_map_nhds).resolve_left
    intro hloc
    have hT: Tendsto (fun t:ℝ=>(x:ℂ)+t*Complex.I) (𝓝[>] 0) (𝓝 (x:ℂ)):=
      (actual_lower_strip_radial_tendsto hr x).mono_right nhdsWithin_le_nhds
    have hEv:∀ᶠ t:ℝ in 𝓝[>] (0:ℝ),(x:ℂ)+t*Complex.I∈V∧0<((x:ℂ)+t*Complex.I).im:=by
      filter_upwards [Ioo_mem_nhdsGT hr] with t ht
      exact ⟨⟨by simpa using hX,by simpa using And.intro ((neg_neg_of_pos hr).trans ht.1) ht.2⟩,by simpa using ht.1⟩
    obtain ⟨t,ht,hC⟩:=(hEv.and (hT.eventually hloc)).exists
    have hPos:=Gpos _ ht.1 ht.2
    rw[hC,G0 x hX] at hPos
    exact lt_irrefl _ hPos
  have hImg:G '' V∈𝓝 (G (x:ℂ)):=hMap (image_mem_map (hVo.mem_nhds hxV))
  rw[heG] at hImg
  filter_upwards [nhdsWithin_le_nhds hImg,self_mem_nhdsWithin] with w hw hwS
  obtain ⟨z,hz,rfl⟩:=hw
  have hzPos:0<z.im:=by
    by_contra! hn
    rcases lt_or_eq_of_le hn with hneg|hzero
    · exact not_lt_of_ge (le_of_lt hwS.1) (Gneg z hz hneg)
    · have hReal:z=(z.re:ℂ):=by apply Complex.ext <;> simp[hzero]
      have h0:(G z).im=0:=by rw[hReal];exact G0 _ hz.1
      linarith[hwS.1]
  have hzB:z∈lowBox (x-1) (x+1) r:=⟨hz.1,hzPos,hz.2.2⟩
  exact ⟨z,⟨hzPos,hz.2.2.trans hR⟩,(Ge hzB).symm⟩

end GeneralMultibrot.ActualALEndTransportInverseGerm
