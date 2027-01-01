/- A true canonical star class pins the lift of every new finite
connector placed in that SAME simply connected physical star.
The two old annular host images are actual connected components in
the original universal strip; their intersections with the single
star select exact terminal lifts, not arbitrary integer shifts. -/
module
public import GeneralMultibrot.ActualDLSectorLiftComponent
public import GeneralMultibrot.ActualDLH4ReferenceHostClass
public import GeneralMultibrot.ActualDLWholeCollarDeck

@[expose] public section
open Set Filter Topology Metric Function Complex unitInterval
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.ActualDLRoofDeckUniqueness
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 2500000

/-- The selected lifted star sheet determined by one actual proper
representative transports every true finite connector through that
star. The exact lower/far host components remain the originally
chosen ones. -/
theorem actual_H4_connectors_in_selected_star {ι:Type*}{Y D W₀ W₁:Set ℂ}
    {N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}(H:Sys Y N P h)(a:Arc P h)
    (hY:IsOpen Y)(hD:IsOpen D)(hDs:IsSimplyConnected D)(hDY:D⊆Y)
    (hW₀:IsOpen W₀)(hW₁:IsOpen W₁)(hW₀Y:W₀⊆Y)(hW₁Y:W₁⊆Y)
    (hC₀:IsPreconnected (D∩W₀))(hC₁:IsPreconnected (D∩W₁))
    {Q₀ Q₁:ℂ→ℂ}{r₀ r₁:ℝ}{M₀ M₁:Filter ℂ}
    (B₀:AF W₀ M₀ Q₀ r₀)(B₁:AF W₁ M₁ Q₁ r₁)
    (E₀:EndTransport Q₀ (P a.e) id r₀ (h a.e))
    (E₁:EndTransport Q₁ (P a.f) id r₁ (h a.f))
    (ζ:ProperIdealPath (h a.e) 0 (h a.e) univ a.J)
    (ξ:C(I,ℂ))(hξ:∀t∈Ioo (0:I) 1,ξ t∈D∧P a.e (ζ.path t)=ξ t)
    {s t:I}(hs:s∈Ioo (0:I) 1)(ht:t∈Ioo (0:I) 1)
    {w₀ w₁:ℂ}(hw₀:w₀∈S r₀)(hw₁:w₁∈S r₁)
    (he₀:ζ.path s=E₀.T w₀)(he₁:ζ.path t=a.T' (E₁.T w₁))
    {x y:ℂ}(hx:x∈W₀)(hy:y∈W₁)(ρ:Path x y)(hρ:∀u:I,ρ u∈D):
    ∃u v:S (h a.e),∃γ:Path u v,
      (∀j:I,P a.e (γ j)=ρ j)∧
      ∃w∈S r₀,∃z∈S r₁,E₀.T w=u∧E₁.T z=a.T v∧Q₀ w=x∧Q₁ z=y:=by
  obtain ⟨L,Lc,Lm,Lp,L₀,_⟩:=actual_sector_component_lift (H.af a.e) hY hD hDs hDY
    (ζ.interior s hs) (by rw [(hξ s hs).2];exact (hξ s hs).1)
  have hAll:∀j∈Ioo (0:I) 1,L (ξ j)=ζ.path j:=(H.af a.e).uniq
    isPreconnected_Ioo (Lc.comp ξ.continuous.continuousOn (fun j hj=>(hξ j hj).1))
    ζ.path.continuous.continuousOn (fun j hj=>Lm ((hξ j hj).1))
    (fun j hj=>(Lp _ (hξ j hj).1).trans ((hξ j hj).2).symm) hs (by rw [←(hξ s hs).2,L₀])
  let T₀:=E₀.T
  let T₁:=a.T'∘E₁.T
  have T₀m:MapsTo T₀ (S r₀) (S (h a.e)):=E₀.m
  have T₀e:∀z∈S r₀,P a.e (T₀ z)=Q₀ z:=fun z hz=>E₀.c z hz
  have T₁m:MapsTo T₁ (S r₁) (S (h a.e)):=a.L.m'.comp E₁.m
  have T₁c:ContinuousOn T₁ (S r₁):=a.L.d'.continuousOn.comp E₁.d.continuousOn E₁.m
  have T₁e:∀z∈S r₁,P a.e (T₁ z)=Q₁ z:=by
    intro z hz
    change P a.e (a.T' (E₁.T z))=Q₁ z
    rw [a.L.symm.c _ (E₁.m hz)]
    exact E₁.c z hz
  have hsW:ξ s∈W₀:=by rw [←(hξ s hs).2,he₀,T₀e _ hw₀];exact B₀.maps hw₀
  have htW:ξ t∈W₁:=by rw [←(hξ t ht).2,he₁,show a.T' (E₁.T w₁)=T₁ w₁ from rfl,T₁e _ hw₁];exact B₁.maps hw₁
  have hRange(Z:Set ℂ)(v:I)(hv:v∈Ioo (0:I) 1)(hvW:ξ v∈Z)
      (hZ:IsPreconnected (D∩Z)):
      L '' (D∩Z)⊆connectedComponentIn (S (h a.e)∩(P a.e)⁻¹'Z) (L (ξ v)):=by
    apply (hZ.image _ (Lc.mono inter_subset_left)).subset_connectedComponentIn
      (mem_image_of_mem _ ⟨(hξ v hv).1,hvW⟩)
    rintro z ⟨b,hb,rfl⟩
    exact ⟨Lm hb.1,by change P a.e (L b)∈Z;rw [Lp _ hb.1];exact hb.2⟩
  have hxD:x∈D:=by simpa only [ρ.source] using hρ 0
  have hyD:y∈D:=by simpa only [ρ.target] using hρ 1
  have hxR:=hRange W₀ s hs hsW hC₀ (mem_image_of_mem L (show x∈D∩W₀ from ⟨hxD,hx⟩))
  rw [hAll _ hs,he₀,actual_whole_collar_component H B₀ hW₀ hW₀Y E₀.d.continuousOn T₀m T₀e w₀ hw₀] at hxR
  have hyR:=hRange W₁ t ht htW hC₁ (mem_image_of_mem L (show y∈D∩W₁ from ⟨hyD,hy⟩))
  rw [hAll _ ht,he₁,show a.T' (E₁.T w₁)=T₁ w₁ from rfl,
    actual_whole_collar_component H B₁ hW₁ hW₁Y T₁c T₁m T₁e w₁ hw₁] at hyR
  obtain ⟨w,hw,hwe⟩:=hxR
  obtain ⟨z,hz,hze⟩:=hyR
  let pathL:Path (L x) (L y):=
    {toFun:=fun u=>L (ρ u)
     continuous_toFun:=Lc.comp_continuous ρ.continuous hρ
     source':=by rw [ρ.source]
     target':=by rw [ρ.target]}
  let u:S (h a.e):=⟨L x,Lm hxD⟩
  let v:S (h a.e):=⟨L y,Lm hyD⟩
  let γ:Path u v:=pathL.codRestrict (fun j=>Lm (hρ j))
  have hγE(j:I):(γ j:ℂ)=L (ρ j):=by
    rw [show γ=pathL.codRestrict (fun j=>Lm (hρ j)) from rfl,Path.codRestrict_coe]
    rfl
  refine ⟨u,v,γ,fun j=>by rw [hγE];exact Lp _ (hρ j),w,hw,z,hz,hwe,?_,?_,?_⟩
  · change E₁.T z=a.T (L y)
    rw [←hze]
    exact (a.L.r _ (E₁.m hz)).symm
  · change T₀ w=L x at hwe
    rw [←T₀e _ hw,hwe,Lp _ hxD]
  · rw [←T₁e _ hz,hze,Lp _ hyD]

end GeneralMultibrot.ActualDLRealAttachment
