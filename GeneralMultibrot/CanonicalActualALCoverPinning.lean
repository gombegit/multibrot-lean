/-
Private general-degree Multibrot AL6.3. Exact matching of the
genuine analytic return lifts to the two original marked
ideal ends of a physical completed fine gap. The actual
path and its actual image fix both integer translates; the
result is a genuine commuting two-end square, not an
arbitrarily chosen compatible lift.
-/
module
public import GeneralMultibrot.CanonicalActualHopMarkCount
public import GeneralMultibrot.CanonicalActualPeripheralUpperEnd

@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalStripAutomorphism (convex_S)
open GeneralMultibrot.CanonicalActualHopMarkCount
noncomputable section
namespace GeneralMultibrot.CanonicalActualALCoverPinning
set_option maxHeartbeats 2300000

/-- The genuine positive analytic covering lift data of one
source and target ordinary ends, with exact both endpoints
maps. No assumed physical boundary extension. -/
structure MarkedCoverIso (P Q F:ℂ→ℂ)(h k:ℝ) where
  T : ℂ→ℂ
  R : ℂ→ℂ
  e : ℤ
  ep : 0<e
  Td : DifferentiableOn ℂ T (S h)
  Rd : DifferentiableOn ℂ R (S k)
  Tm : MapsTo T (S h) (S k)
  Rm : MapsTo R (S k) (S h)
  RT : ∀ z∈S h,R (T z)=z
  TR : ∀ z∈S k,T (R z)=z
  phys : ∀ z∈S h,Q (T z)=F (P z)
  per : ∀ z∈S h,T (z+1)=T z+e
  low : ∀ ε>0,∃ δ>0,∀ z∈S h,z.im<δ→(T z).im<ε
  rlow : ∀ ε>0,∃ δ>0,∀ z∈S k,z.im<δ→(R z).im<ε
  b : ℝ→ℝ
  a : ℝ→ℝ
  bm : StrictMono b
  am : StrictMono a
  ab : ∀ x,a (b x)=x
  ba : ∀ y,b (a y)=y
  blo : ∀ x:ℝ,Tendsto T (𝓝[S h] (x:ℂ)) (𝓝 (b x:ℂ))
  alo : ∀ y:ℝ,Tendsto R (𝓝[S k] (y:ℂ)) (𝓝 (a y:ℂ))
  rup : ∀ y:ℝ,∃ x:ℝ,Tendsto R (𝓝[S k] ((y:ℂ)+k*Complex.I)) (𝓝 ((x:ℂ)+h*Complex.I))

/-- Every actual holomorphic covering lift with positive lower
degree has full MarkedCoverIso data, including genuine inverse
ordinary boundary maps. -/
theorem actual_AL_cover_iso_from_lift {P Q F T R:ℂ→ℂ}{h k:ℝ}{e:ℤ}
    (hh:0<h)(he:0<e)(Td:DifferentiableOn ℂ T (S h))(Rd:DifferentiableOn ℂ R (S k))
    (Tm:MapsTo T (S h) (S k))(Rm:MapsTo R (S k) (S h))
    (RT:∀z∈S h,R (T z)=z)(TR:∀z∈S k,T (R z)=z)
    (Te:∀z∈S h,Q (T z)=F (P z))(Tp:∀z∈S h,T (z+1)=T z+e)
    (Tlow:∀ε>0,∃δ>0,∀z∈S h,z.im<δ→(T z).im<ε):
    ∃ C:MarkedCoverIso P Q F h k,C.T=T∧C.R=R∧C.e=e:=by
  have Ti:InjOn T (S h):=fun x hx y hy eq=>by rw [←RT x hx,←RT y hy,eq]
  obtain ⟨G,b,Gc,Gd,Gi,GE,Gneg,bc,bm,bp,Gax,hlim⟩:=actual_reflected_peripheral_boundary hh he Td Tm Ti Tp Tlow
  have bs:=actual_periodic_real_cover_surjective he bc bp
  let a:=Function.invFun b
  have ba:∀y,b (a y)=y:=Function.rightInverse_invFun bs
  have ab:∀x,a (b x)=x:=Function.leftInverse_invFun bm.injective
  have am:StrictMono a:=by
    intro x y hxy
    by_contra! hn
    have hh:=bm.monotone hn
    rw [ba,ba] at hh
    exact hxy.not_ge hh
  have hInv(y:ℝ):Tendsto R (𝓝[S k] (y:ℂ)) (𝓝 (a y:ℂ)):=by
    have h:=actual_reflected_cover_inverse_mark (k:=k) hh RT Gd Gi GE Gneg Gax (a y)
    rwa [ba] at h
  have Rper:=actual_peripheral_reverse_deck Tm Rm RT TR Tp
  have Rlow:=actual_reflected_inverse_low (h:=h) he Rper (fun y=>⟨a y,hInv y⟩)
  have Rup:=actual_peripheral_upper_inverse_limits hh he Td Rd Tm Rm RT TR Tp Rlow
  exact ⟨⟨T,R,e,he,Td,Rd,Tm,Rm,RT,TR,Te,Tp,Tlow,Rlow,b,a,bm,am,ab,ba,hlim,hInv,Rup⟩,rfl,rfl,rfl⟩

/-- The two actual low-end lifted paths project to precisely
the same physical path. Choose one common low point in the
true low injectivity collar; one integer translate then
identifies the entire paths by actual covering uniqueness. -/
theorem actual_AL_pin_path_deck {Y:Set ℂ}{N:Filter ℂ}{Q:ℂ→ℂ}{h:ℝ}
    (A:AF Y N Q h){g j:I→ℂ}
    (gc:ContinuousOn g (Ioo (0:I) 1))(jc:ContinuousOn j (Ioo (0:I) 1))
    (gm:MapsTo g (Ioo (0:I) 1) (S h))(jm:MapsTo j (Ioo (0:I) 1) (S h))
    (hEq:∀t∈Ioo (0:I) 1,Q (g t)=Q (j t))
    (hLow:∀ε>0,∃t∈Ioo (0:I) 1,(g t).im<ε∧(j t).im<ε):
    ∃n:ℤ,∀t∈Ioo (0:I) 1,j t=g t+n:=by
  obtain ⟨ε,hε,hInj⟩:=A.inj
  obtain ⟨t₀,ht₀,hg,hj⟩:=hLow ε hε
  obtain ⟨n,hn⟩:=hInj _ (gm ht₀) _ (jm ht₀) hg hj (hEq _ ht₀)
  refine ⟨n,A.uniq isPreconnected_Ioo jc (gc.add continuousOn_const) jm ?_ ht₀ hn⟩
  intro t ht
  rw [A.per (gm ht) n]
  exact (hEq _ ht).symm

/-- Simultaneous arbitrarily low values of two real-parameter
lifted paths follow from actual ideal limits at either end.
No uniform boundary continuity of the physical domain. -/
theorem actual_AL_low_pair_from_limits {G J:ℝ→ℂ}{f:Filter ℝ}[f.NeBot]
    {x y:ℝ}(hG:Tendsto G f (𝓝 (x:ℂ)))(hJ:Tendsto J f (𝓝 (y:ℂ)))
    (hf:∀ᶠ t in f,t∈Ioo (0:ℝ) 1):
    ∀ε>0,∃t∈Ioo (0:ℝ) 1,(G t).im<ε∧(J t).im<ε:=by
  intro ε hε
  have hG' : ∀ᶠ t in f,(G t).im<ε:=(continuous_im.continuousAt.tendsto.comp hG).eventually
    (gt_mem_nhds (by simpa using hε))
  have hJ' : ∀ᶠ t in f,(J t).im<ε:=(continuous_im.continuousAt.tendsto.comp hJ).eventually
    (gt_mem_nhds (by simpa using hε))
  exact (hf.and (hG'.and hJ')).exists

/-- Original source/image nontrivial arcs, with both genuine
end lifts pinned by their real actual path limits. Matching
these actual original paths forces BOTH integer shifts and
then the full analytic two-end square globally by AF lift
uniqueness in the actual strip. No sheet choice is abstract. -/
theorem actual_AL_pin_essential_square {ι κ:Type*}
    {Y Y':Set ℂ}{N:ι→Filter ℂ}{N':κ→Filter ℂ}
    {P:ι→ℂ→ℂ}{Q:κ→ℂ→ℂ}{h:ι→ℝ}{k:κ→ℝ}
    (HS:Sys Y N P h)(HT:Sys Y' N' Q k)(a:Arc P h)(b:Arc Q k){F:ℂ→ℂ}
    (L:MarkedCoverIso (P a.e) (Q b.e) F (h a.e) (k b.e))
    (M:MarkedCoverIso (P a.f) (Q b.f) F (h a.f) (k b.f))
    {J K J' K':Set ℝ}(α:ProperIdealPath (h a.e) 0 (h a.e) J K)
    (β:ProperIdealPath (k b.e) 0 (k b.e) J' K')
    (hPhys:∀t∈Ioo (0:I) 1,Q b.e (β.path t)=F (P a.e (α.path t)))
    {x y:ℝ}(hα:Tendsto (a.T∘(actualProperPath α).extend) (𝓝[<] (1:ℝ))
      (𝓝[S (h a.f)] (x:ℂ)))
    (hβ:Tendsto (b.T∘(actualProperPath β).extend) (𝓝[<] (1:ℝ))
      (𝓝[S (k b.f)] (y:ℂ))):
    ∃n m:ℤ,
      (∀t∈Ioo (0:I) 1,β.path t=L.T (α.path t)+n)∧
      (∀t∈Ioo (0:I) 1,b.T (β.path t)=M.T (a.T (α.path t))+m)∧
      (∀z∈S (h a.e),b.T (L.T z+n)=M.T (a.T z)+m):=by
  let A:=actualProperPath α
  let B:=actualProperPath β
  have ha:=actual_proper_lower_start_limit α
  have hb:=actual_proper_lower_start_limit β
  have hL:=((L.blo (α.path 0).re).comp ha)
  have hLow:=actual_AL_low_pair_from_limits hL (hb.mono_right nhdsWithin_le_nhds)
    (Ioo_mem_nhdsGT one_pos)
  have hLow' : ∀ε>0,∃t∈Ioo (0:I) 1,(L.T (α.path t)).im<ε∧(β.path t).im<ε:=by
    intro ε hε
    obtain ⟨t,ht,h₁,h₂⟩:=hLow ε hε
    rw [Function.comp_apply,Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩] at h₁
    rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩] at h₂
    exact ⟨⟨t,ht.1.le,ht.2.le⟩,⟨ht.1,ht.2⟩,h₁,h₂⟩
  obtain ⟨n,hn⟩:=actual_AL_pin_path_deck (HT.af b.e)
    (L.Td.continuousOn.comp α.path.continuous.continuousOn α.interior)
    β.path.continuous.continuousOn (L.Tm.comp α.interior) β.interior
    (fun t ht=> (L.phys _ (α.interior t ht)).trans (hPhys t ht).symm) hLow'
  have hM:=((M.blo x).comp hα)
  have hLowFar:=actual_AL_low_pair_from_limits hM (hβ.mono_right nhdsWithin_le_nhds)
    (Ioo_mem_nhdsLT one_pos)
  have hLowFar' : ∀ε>0,∃t∈Ioo (0:I) 1,(M.T (a.T (α.path t))).im<ε∧(b.T (β.path t)).im<ε:=by
    intro ε hε
    obtain ⟨t,ht,h₁,h₂⟩:=hLowFar ε hε
    change (M.T (a.T (A.extend t))).im<ε at h₁
    change (b.T (B.extend t)).im<ε at h₂
    rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩] at h₁ h₂
    exact ⟨⟨t,ht.1.le,ht.2.le⟩,⟨ht.1,ht.2⟩,h₁,h₂⟩
  obtain ⟨m,hm⟩:=actual_AL_pin_path_deck (HT.af b.f)
    (M.Td.continuousOn.comp (a.L.d.continuousOn.comp α.path.continuous.continuousOn α.interior)
      (a.L.m.comp α.interior))
    (b.L.d.continuousOn.comp β.path.continuous.continuousOn β.interior)
    (M.Tm.comp (a.L.m.comp α.interior)) (b.L.m.comp β.interior)
    (fun t ht=>by simp only [Function.comp_apply];rw [M.phys _ (a.L.m (α.interior t ht)),a.L.c _ (α.interior t ht),
      b.L.c _ (β.interior t ht),hPhys t ht]) hLowFar'
  let t₀:I:=⟨1/2,by norm_num,by norm_num⟩
  have ht₀:t₀∈Ioo (0:I) 1:=by
    constructor
    · change (0:ℝ)<1/2;norm_num
    · change (1/2:ℝ)<1;norm_num
  simp only [Function.comp_apply] at hn hm
  have hBase:= hm t₀ ht₀
  rw [hn t₀ ht₀] at hBase
  refine ⟨n,m,hn,hm,?_⟩
  apply (HT.af b.f).uniq (convex_S _).isPreconnected
    (b.L.d.continuousOn.comp (L.Td.continuousOn.add continuousOn_const) (fun z hz=>add_mem (L.Tm hz) n))
    ((M.Td.continuousOn.comp a.L.d.continuousOn a.L.m).add continuousOn_const)
    (fun z hz=>b.L.m (add_mem (L.Tm hz) n)) ?_ (α.interior t₀ ht₀) hBase
  intro z hz
  change Q b.f (b.T (L.T z+n))=Q b.f (M.T (a.T z)+m)
  rw [b.L.c _ (add_mem (L.Tm hz) n),(HT.af b.e).per (L.Tm hz) n,L.phys _ hz,
    (HT.af b.f).per (M.Tm (a.L.m hz)) m,M.phys _ (a.L.m hz),a.L.c _ hz]

end GeneralMultibrot.CanonicalActualALCoverPinning
