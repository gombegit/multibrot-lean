/- Actual proper completed star-reference transport after exact
oriented arc dictionary, with no analytic metric transferred
through the QC chart. Source and model ideal far feet are literal
coordinates of the same fixed proper reference. Reconstructed
proof source, fresh verification pending. -/
module
public import GeneralMultibrot.ActualALLagMarkedClassDictionary
public import GeneralMultibrot.ActualALTopologicalProperPath
public import GeneralMultibrot.CanonicalActualIntrinsicPathImage

@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.ActualALTopologicalEndTransport GeneralMultibrot.ActualALTopologicalClassDictionary
open GeneralMultibrot.ActualALTopologicalProperPath GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalActualIntrinsicPathImage
noncomputable section
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 2100000

/-- Proper far references transport through the literal covering
square. The entire target path is one true proper ideal path,
not merely a set of projected points. -/
theorem actual_AL_transport_proper_arc_reference {ι:Type*}{X Y:Set ℂ}{N N':ι→Filter ℂ}
    {P Q:ι→ℂ→ℂ}{h k:ι→ℝ}{J:ℂ→ℂ}(H:Sys X N P h)(K:Sys Y N' Q k)
    (E:∀i,TopologicalEndTransport (P i) (Q i) J (h i) (k i))
    (a:Arc P h)(B:ArcImage E a)
    (β:ProperIdealPath (h a.e) 0 (h a.e) univ a.J):
    ∃γ:ProperIdealPath (k B.arc.e) 0 (k B.arc.e) univ B.arc.J,
      γ.path 0=((E a.e).b (β.path 0).re:ℂ)∧
      ∀t∈Ioo (0:I) 1,Q B.arc.e (γ.path t)=J (P a.e (β.path t)):=by
  obtain ⟨r,hrc,hra,hrm,hr,hr'⟩:=actual_far_boundary_both H a
  obtain ⟨s,hsc,hsa,hsm,hs,hs'⟩:=actual_far_boundary_both K B.arc
  obtain ⟨a₀,b₀,c₀,d₀,C⟩:=H.cf a.L a.N
  obtain ⟨y,hy⟩:=C.lim_up a.L.m β.finish.1
  have he:β.path 1=((β.path 1).re:ℂ)+h a.e*Complex.I:=by
    apply Complex.ext
    · simp
    · simpa using β.finish.2
  rw [←he] at hy
  have hy':Tendsto a.T (𝓝[S (h a.e)] (β.path 1)) (𝓝[S (h a.f)] (y:ℂ)):=
    tendsto_nhdsWithin_iff.mpr ⟨hy,eventually_mem_nhdsWithin.mono fun _ hz=>a.L.m hz⟩
  have hFar:=actual_proper_far_coordinate_eq hr β hy'
  obtain ⟨γ,hγ0,hγ1,hγ⟩:=actual_topological_proper_far_path H K a B.arc rfl rfl
    (E a.e) (E a.f) B.sq hr hs β hFar
  have hJ:(γ.path 1).re∈B.arc.J:=by rw[hγ1];simpa using hsm (mem_univ ((E a.f).b y))
  let γ':ProperIdealPath (k B.arc.e) 0 (k B.arc.e) univ B.arc.J:=
    ⟨γ.path,γ.interior,γ.start,⟨hJ,γ.finish.2⟩⟩
  exact ⟨γ',hγ0,hγ⟩

/-- The exact reverse covering square of the SAME chosen forward
arc image, from the aligned reciprocal whole-strip maps. -/
theorem actual_AL_reverse_arc_image {ι:Type*}{P Q:ι→ℂ→ℂ}{h k:ι→ℝ}{J:ℂ≃ₜℂ}
    (E:∀i,TopologicalEndTransport (P i) (Q i) J (h i) (k i))
    (R:∀i,TopologicalEndTransport (Q i) (P i) J.symm (k i) (h i))
    (hRE:∀i z,z∈S (h i)→(R i).T ((E i).T z)=z)
    (hER:∀i z,z∈S (k i)→(E i).T ((R i).T z)=z)
    (a:Arc P h)(B:ArcImage E a):
    ∃A:ArcImage R B.arc,A.arc=a:=by
  have hs(z:ℂ)(hz:z∈S (k B.arc.e)):a.T ((R B.arc.e).T z)=(R B.arc.f).T (B.arc.T z):=by
    have hw:((R a.e).T z)∈S (h a.e):=(R a.e).maps hz
    have hB:=B.sq _ hw
    change B.arc.T ((E a.e).T ((R a.e).T z))=(E a.f).T (a.T ((R a.e).T z)) at hB
    rw[hER a.e z hz] at hB
    change a.T ((R a.e).T z)=(R a.f).T (B.arc.T z)
    rw[hB,hRE a.f _ (a.L.m hw)]
  let A:ArcImage R B.arc:=⟨a.T,a.T',a.L,a.N,hs⟩
  exact ⟨A,rfl⟩

/-- Actual model H1 star reference returns to the same original
analytic class. The input model H1 result is explicit and all
physical and marked projection equations are exact. -/
theorem actual_AL_model_reference_to_original {ι:Type*}{X Y Z:Set ℂ}{N N' M:ι→Filter ℂ}
    {P Q V:ι→ℂ→ℂ}{h k l:ι→ℝ}{J:ℂ≃ₜℂ}{e:ℂ→ℂ}
    (H:Sys X N P h)(K:Sys Y N' Q k)(L:Sys Z M V l)
    (E:∀i,TopologicalEndTransport (P i) (Q i) J (h i) (k i))
    (R:∀i,TopologicalEndTransport (Q i) (P i) J.symm (k i) (h i))
    (U:∀i,TopologicalEndTransport (P i) (V i) e (h i) (l i))
    (hRE:∀i z,z∈S (h i)→(R i).T ((E i).T z)=z)
    (hER:∀i z,z∈S (k i)→(E i).T ((R i).T z)=z)
    (a:Arc P h)(B:ArcImage E a)(A:ArcImage U a)
    (β:ProperIdealPath (k B.arc.e) 0 (k B.arc.e) univ B.arc.J)
    (ξ:C(I,ℂ))(hξ:∀t∈Ioo (0:I) 1,Q B.arc.e (β.path t)=ξ t):
    ∃β₀:ProperIdealPath (h a.e) 0 (h a.e) univ a.J,
    ∃β₁:ProperIdealPath (l A.arc.e) 0 (l A.arc.e) univ A.arc.J,
      β₀.path 0=((R a.e).b (β.path 0).re:ℂ)∧
      β₁.path 0=((U a.e).b ((R a.e).b (β.path 0).re):ℂ)∧
      (∀t∈Ioo (0:I) 1,P a.e (β₀.path t)=J.symm (ξ t))∧
      ∀t∈Ioo (0:I) 1,V A.arc.e (β₁.path t)=e (J.symm (ξ t)):=by
  obtain ⟨A',hA'⟩:=actual_AL_reverse_arc_image E R hRE hER a B
  obtain ⟨β',hβ'0,hβ'⟩:=actual_AL_transport_proper_arc_reference K H R B.arc A' β
  have hTransfer : ∀ a' : Arc P h, a' = a →
      ∀ δ : ProperIdealPath (h a'.e) 0 (h a'.e) univ a'.J,
        ∃ γ : ProperIdealPath (h a.e) 0 (h a.e) univ a.J, γ.path = δ.path := by
    rintro _ rfl δ
    exact ⟨δ,rfl⟩
  obtain ⟨β₀,hpath⟩ := hTransfer A'.arc hA' β'
  have hβ₀:∀t∈Ioo (0:I) 1,P a.e (β₀.path t)=J.symm (ξ t):=by
    intro t ht
    have he:=hβ' t ht
    rw[hξ t ht] at he
    rw [hpath]
    simpa only [hA'] using he
  have hβ₀0:β₀.path 0=((R a.e).b (β.path 0).re:ℂ):=by
    rw [hpath]
    exact hβ'0
  obtain ⟨β₁,hβ₁0,hβ₁⟩:=actual_AL_transport_proper_arc_reference H L U a A β₀
  refine ⟨β₀,β₁,hβ₀0,?_,hβ₀,?_⟩
  · rw[hβ₁0,hβ₀0,Complex.ofReal_re]
  · intro t ht
    rw[hβ₁ t ht,hβ₀ t ht]

end GeneralMultibrot.ActualALMeasuredSelection
