/- A genuine simple interior physical path with completed endpoints
outside the punctured domain is homeomorphic to its open trace,
even when the two physical endpoints coincide. Equal physical
traces give a literal homeomorphic reparametrization, so two
actual proper HP lifts intersect only if their full lifted
traces coincide. This is essential for BOTH oriented classes.
Reconstructed source awaiting kernel verification. -/
module
public import GeneralMultibrot.ActualALMarkedPairProperPath
public import GeneralMultibrot.CanonicalActualPathGeodesicStraightening

@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
noncomputable section
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 2800000

/-- The open physical trace of an interior-simple completed path
is genuinely parametrized by the open interval. Proof of inverse
continuity uses compactness of the entire original interval and
exclusion of its endpoints from the trace. -/
theorem actual_AL_open_trace_homeomorph {Y:Set ℂ}
    (γ:C(I,ℂ))(hI:InjOn γ (Ioo (0:I) 1))
    (hY:∀t∈Ioo (0:I) 1,γ t∈Y)(h0:γ 0∉Y)(h1:γ 1∉Y):
    ∃E:(Ioo (0:I) 1)≃ₜ(γ '' Ioo (0:I) 1),∀t,((E t):ℂ)=γ t:=by
  let U:=Ioo (0:I) 1
  let T:=γ '' U
  let f:U→T:=fun t=>⟨γ t,mem_image_of_mem γ t.property⟩
  have hf:Continuous f:=(γ.continuous.comp continuous_subtype_val).subtype_mk _
  have hfI:Injective f:=by
    intro s t he
    exact Subtype.ext (hI s.property t.property (congrArg Subtype.val he))
  have hfS:Surjective f:=by
    intro z
    obtain ⟨t,ht,he⟩:=z.property
    exact ⟨⟨t,ht⟩,Subtype.ext he⟩
  have hfC:IsClosedMap f:=by
    intro C hC
    obtain ⟨D,hD,hCD⟩:=isClosed_induced_iff.mp hC
    have hDC:IsCompact D:=hD.isCompact
    have hDγ:IsClosed (γ '' D):=(hDC.image γ.continuous).isClosed
    have hEq:f '' C=(Subtype.val:T→ℂ)⁻¹'(γ '' D):=by
      ext z
      constructor
      · rintro ⟨t,ht,rfl⟩
        exact ⟨t,show (t:I)∈D from hCD.ge ht,rfl⟩
      · rintro ⟨t,ht,he⟩
        have hzY:(z:ℂ)∈Y:=by
          obtain ⟨s,hs,hs'⟩:=z.property
          exact hs' ▸ hY s hs
        have ht0:t≠0:=fun e=>h0 (by rw [e] at he;exact he.symm ▸ hzY)
        have ht1:t≠1:=fun e=>h1 (by rw [e] at he;exact he.symm ▸ hzY)
        have htU:t∈U:=⟨lt_of_le_of_ne (unitInterval.nonneg t) ht0.symm,
          lt_of_le_of_ne (unitInterval.le_one t) ht1⟩
        have htC:(⟨t,htU⟩:U)∈C:=hCD ▸ ht
        exact ⟨⟨t,htU⟩,htC,Subtype.ext he⟩
    rw [hEq]
    exact hDγ.preimage continuous_subtype_val
  let E:U≃ₜT:=(Equiv.ofBijective f ⟨hfI,hfS⟩).toHomeomorphOfContinuousClosed hf hfC
  exact ⟨E,fun _=>rfl⟩

/-- Equal complete interior traces give a genuine continuous
bijection of the open real parameter intervals, with pointwise
equality of the original projected paths. -/
theorem actual_AL_same_trace_reparam {Y:Set ℂ}(γ η:C(I,ℂ))
    (hγI:InjOn γ (Ioo (0:I) 1))(hηI:InjOn η (Ioo (0:I) 1))
    (hγ:∀t∈Ioo (0:I) 1,γ t∈Y)(hη:∀t∈Ioo (0:I) 1,η t∈Y)
    (hγ0:γ 0∉Y)(hγ1:γ 1∉Y)(hη0:η 0∉Y)(hη1:η 1∉Y)
    (he:γ '' Ioo (0:I) 1=η '' Ioo (0:I) 1):
    ∃R:(Ioo (0:I) 1)≃ₜ(Ioo (0:I) 1),∀t,η (R t)=γ t:=by
  obtain ⟨E,hE⟩:=actual_AL_open_trace_homeomorph γ hγI hγ hγ0 hγ1
  obtain ⟨F,hF⟩:=actual_AL_open_trace_homeomorph η hηI hη hη0 hη1
  let R:=E.trans ((Homeomorph.setCongr he).trans F.symm)
  refine ⟨R,fun t=>?_⟩
  have h:=congrArg Subtype.val (F.apply_symm_apply ((Homeomorph.setCongr he) (E t)))
  change (F (R t):ℂ)=(E t:ℂ) at h
  rwa [hF,hE] at h

/-- Actual projected complete HP traces which coincide have
disjoint or identical actual lifted open traces. No injectivity
of the whole physical universal covering is postulated. -/
theorem actual_AL_equal_projected_trace_lifts {ι:Type*}{Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    (H:Sys Y N P h)(base:ι){a b c d:ℝ}
    (u:Path (a:ℂ) (b:ℂ))(v:Path (c:ℂ) (d:ℂ))
    (hu:∀t∈Ioo (0:I) 1,u t∈upperHP)(hv:∀t∈Ioo (0:I) 1,v t∈upperHP)
    (γ η:C(I,ℂ))(hγI:InjOn γ (Ioo (0:I) 1))(hηI:InjOn η (Ioo (0:I) 1))
    (hγ0:γ 0∉Y)(hγ1:γ 1∉Y)(hη0:η 0∉Y)(hη1:η 1∉Y)
    (hγ:∀t∈Ioo (0:I) 1,physicalHP (P base) (h base) (u t)=γ t)
    (hη:∀t∈Ioo (0:I) 1,physicalHP (P base) (h base) (v t)=η t)
    (he:γ '' Ioo (0:I) 1=η '' Ioo (0:I) 1):
    Disjoint (u '' Ioo (0:I) 1) (v '' Ioo (0:I) 1)∨
      u '' Ioo (0:I) 1=v '' Ioo (0:I) 1:=by
  by_cases hDis:Disjoint (u '' Ioo (0:I) 1) (v '' Ioo (0:I) 1)
  · exact Or.inl hDis
  right
  obtain ⟨z,⟨s,hs,rfl⟩,⟨t,ht,hte⟩⟩:=not_disjoint_iff.mp hDis
  have hγY:∀t∈Ioo (0:I) 1,γ t∈Y:=fun t ht=>hγ t ht ▸ physicalHP_maps H base (hu t ht)
  have hηY:∀t∈Ioo (0:I) 1,η t∈Y:=fun t ht=>hη t ht ▸ physicalHP_maps H base (hv t ht)
  obtain ⟨R,hR⟩:=actual_AL_same_trace_reparam γ η hγI hηI hγY hηY hγ0 hγ1 hη0 hη1 he
  let J:=Ioo (0:I) 1
  let s₀:J:=⟨s,hs⟩
  have hsR:(R s₀:I)=t:=hηI (R s₀).property ht (by
    rw [hR,←hγ s hs,←hη t ht,hte])
  let f:J→ℂ:=fun x=>sl (h base) (u x)
  let g:J→ℂ:=fun x=>sl (h base) (v (R x))
  have hf:Continuous f:=(sl_diff _).continuousOn.comp_continuous
    (u.continuous.comp continuous_subtype_val) (fun x=>hu x x.property)
  have hg:Continuous g:=(sl_diff _).continuousOn.comp_continuous
    (v.continuous.comp (continuous_subtype_val.comp R.continuous)) (fun x=>hv _ (R x).property)
  have hfS:MapsTo f univ (S (h base)):=fun x _=>sl_maps (H.pos _) (hu x x.property)
  have hP:∀x∈(univ:Set J),P base (f x)=P base (g x):=by
    intro x hx
    change physicalHP (P base) (h base) (u x)=physicalHP (P base) (h base) (v (R x))
    rw [hγ _ x.property,hη _ (R x).property,hR]
  have hEq:f s₀=g s₀:=by dsimp [f,g];rw [hsR,hte]
  letI:PreconnectedSpace J:=isPreconnected_iff_preconnectedSpace.1 isPreconnected_Ioo
  have hAll:= (H.af base).uniq isPreconnected_univ hf.continuousOn hg.continuousOn hfS hP (mem_univ s₀) hEq
  have hLift(x:J):u x=v (R x):=by
    have e:=congrArg (se (h base)) (hAll x (mem_univ x))
    simpa [f,g,se_sl (H.pos _) (hu x x.property),se_sl (H.pos _) (hv _ (R x).property)] using e
  ext w
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨R ⟨x,hx⟩,(R ⟨x,hx⟩).property,(hLift ⟨x,hx⟩).symm⟩
  · rintro ⟨x,hx,rfl⟩
    let x₀:J:=⟨x,hx⟩
    refine ⟨R.symm x₀,(R.symm x₀).property,?_⟩
    simpa [x₀] using hLift (R.symm x₀)

end GeneralMultibrot.ActualALMeasuredSelection
