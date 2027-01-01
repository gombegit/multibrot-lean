/- Reconstructed after cloud filesystem rollback. All added source is pending
kernel verification. Exact full rectangle and compact proper homotopy, no
physical Julia boundary extension. -/
module
public import GeneralMultibrot.CanonicalFullMarkedFlower
public import GeneralMultibrot.ActualOpenSquareProperCore
public import GeneralMultibrot.CanonicalActualProperClassHomotopySplit
public import GeneralMultibrot.CanonicalActualInternalGapReplacement
public import GeneralMultibrot.CanonicalActualIntrinsicPathImage

@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.FoliatedRectangleFlow
open GeneralMultibrot.ActualOpenSquareProperCore
open GeneralMultibrot.CanonicalActualIntrinsicPathImage
noncomputable section
namespace GeneralMultibrot.ActualALFullRectangleProperSlide
set_option maxHeartbeats 1800000

/-- Full coordinate of a literal proper marked path, including the genuine
finite real ideal endpoints. -/
theorem actual_AL_literal_proper_full_coordinate
    {ι:Type*}{Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    {H:Sys Y N P h}{a:Arc P h}(M:FullMarkedFlower H a)
    (α:ProperIdealPath (h a.e) 0 (h a.e) univ a.J):
    ∃u:C(I,ℂ), (∀t∈Ioo (0:I) 1,u t=M.M.R.Ψ (α.path t))∧
      (∀t∈Ioo (0:I) 1,u t∈Bx M.M.R.W)∧
      (u 0).re∈Ioo 0 M.M.R.W∧(u 0).im=0∧
      (u 1).re∈Ioo 0 M.M.R.W∧(u 1).im=1:=by
  let p:=actualProperPath α
  let z:ℝ→ℂ:=M.M.R.Ψ∘p.extend
  have hm:MapsTo p.extend (Ioo (0:ℝ) 1) (S (h a.e)):=by
    intro t ht
    rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩]
    exact α.interior _ ht
  have zc:ContinuousOn z (Ioo (0:ℝ) 1):=
    M.M.R.q.d'.continuousOn.comp p.continuous_extend.continuousOn hm
  obtain ⟨r,hrc,hra,hrm,hr,hr'⟩:=actual_far_boundary_both H a
  obtain ⟨_,_,_,_,C⟩:=H.cf a.L a.N
  obtain ⟨y,hy⟩:=C.lim_up a.L.m α.finish.1
  have hpEnd:α.path 1=((α.path 1).re:ℂ)+(h a.e : ℂ)*Complex.I:=by apply Complex.ext <;> simp [α.finish.2]
  rw [←hpEnd] at hy
  have hy':Tendsto a.T (𝓝[S (h a.e)] (α.path 1)) (𝓝[S (h a.f)] (y:ℂ)):=
    tendsto_nhdsWithin_iff.mpr ⟨hy,eventually_mem_nhdsWithin.mono fun _ hz=>a.L.m hz⟩
  have hp1:=actual_proper_far_coordinate_eq hr α hy'
  have p0:=actual_proper_lower_start_limit α
  have p1:Tendsto p.extend (𝓝[<] (1:ℝ)) (𝓝[S (h a.e)] ((r y:ℂ)+(h a.e : ℂ)*Complex.I)):=by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have e:p.extend 1=(r y:ℂ)+(h a.e : ℂ)*Complex.I:=by rw [Path.extend_one,hp1]
      rw [←e]
      exact p.continuous_extend.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT one_pos] with t ht using hm ht
  have h0:Tendsto z (𝓝[>] (0:ℝ)) (𝓝 (M.M.lower (α.path 0).re:ℂ)):=(M.M.lowerLim _).comp p0
  have h1:Tendsto z (𝓝[<] (1:ℝ)) (𝓝 ((M.M.upper y:ℂ)+Complex.I)):=by
    refine ((M.M.upperLim y).comp ((hr' y).comp p1)).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT one_pos] with t ht
    change M.M.R.Ψ (a.T' (a.T (p.extend t)))=M.M.R.Ψ (p.extend t)
    rw [a.L.l _ (hm ht)]
  let u:=Path.ofContinuousOnIoo one_pos zc h0 h1
  have hu(t:I)(ht:t∈Ioo (0:I) 1):u t=M.M.R.Ψ (α.path t):=by
    have he:=Path.ofContinuousOnIoo_apply_of_mem_Ioo one_pos zc h0 h1 ht
    simpa [u,z,p,AffineMap.lineMap_apply_ring,actualProperPath,Path.extend_apply _ t.2] using he
  refine ⟨u.toContinuousMap,hu,fun t ht=>by change u t ∈ Bx M.M.R.W; rw [hu t ht]; exact M.M.R.q.m' (α.interior t ht),?_,?_,?_,?_⟩
  · change (u 0).re∈Ioo 0 M.M.R.W;rw [u.source];simpa using M.M.lowerMaps (mem_univ (α.path 0).re)
  · change (u 0).im=0;rw [u.source];simp
  · change (u 1).re∈Ioo 0 M.M.R.W;rw [u.target];simpa using M.M.upperMaps (mem_univ y)
  · change (u 1).im=1;rw [u.target];simp

/-- A homotopy inside the true full rectangle is physically proper, even
though the full physical rectangle projection need not be injective. -/
theorem actual_AL_full_rectangle_proper_slide
    {ι:Type*}{Y:Set ℂ}{K:ι→Set ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    {H:Sys Y (fun i=>𝓝ˢ (K i)) P h}{a:Arc P h}(M:FullMarkedFlower H a)
    (hKY:∀i,Disjoint (K i) Y)(u v:C(I,ℂ))
    (hu:∀t∈Ioo (0:I) 1,u t∈Bx M.M.R.W)(hv:∀t∈Ioo (0:I) 1,v t∈Bx M.M.R.W)
    (hu0:(u 0).re∈Ioo 0 M.M.R.W∧(u 0).im=0)(hv0:(v 0).re∈Ioo 0 M.M.R.W∧(v 0).im=0)
    (hu1:(u 1).re∈Ioo 0 M.M.R.W∧(u 1).im=1)(hv1:(v 1).re∈Ioo 0 M.M.R.W∧(v 1).im=1):
    ∃ F:I×J→Y,IsProperMap F∧
      (∀t:J,(F (0,t):ℂ)=P a.e (M.M.R.Φ (u ⟨t.1,t.2.1.le,t.2.2.le⟩)))∧
      ∀t:J,(F (1,t):ℂ)=P a.e (M.M.R.Φ (v ⟨t.1,t.2.1.le,t.2.2.le⟩)):=by
  let H₀:C(I×I,ℂ):=⟨fun q=>(1-(q.1:ℝ)) • u q.2+(q.1:ℝ) • v q.2,by fun_prop⟩
  let k:=P a.e∘M.M.R.Φ
  have hk:DifferentiableOn ℂ k (Bx M.M.R.W):=(H.af a.e).diff.comp M.M.R.q.d M.M.R.q.m
  have km:MapsTo k (Bx M.M.R.W) Y:=(H.af a.e).maps.comp M.M.R.q.m
  have hB:Convex ℝ (Bx M.M.R.W):=((convex_Ioo _ _).linear_preimage Complex.reLm).inter ((convex_Ioo _ _).linear_preimage Complex.imLm)
  have hm:MapsTo H₀ E (Bx M.M.R.W):=fun q hq=>hB (hu _ hq) (hv _ hq) (one_sub_nonneg q.1) (nonneg q.1) (sub_add_cancel _ _)
  have h0(s:I):(H₀ (s,0)).re∈Ioo 0 M.M.R.W∧(H₀ (s,0)).im=0:=by
    change (((1-(s:ℝ)) • u 0+(s:ℝ) • v 0).re∈Ioo 0 M.M.R.W)∧(((1-(s:ℝ)) • u 0+(s:ℝ) • v 0).im=0)
    constructor
    · rw [Complex.add_re,Complex.real_smul,Complex.real_smul,Complex.re_ofReal_mul,Complex.re_ofReal_mul]
      exact (convex_Ioo _ _) hu0.1 hv0.1 (one_sub_nonneg s) (nonneg s) (sub_add_cancel _ _)
    · rw [Complex.add_im,Complex.real_smul,Complex.real_smul,Complex.im_ofReal_mul,Complex.im_ofReal_mul,hu0.2,hv0.2];ring
  have h1(s:I):(H₀ (s,1)).re∈Ioo 0 M.M.R.W∧(H₀ (s,1)).im=1:=by
    change (((1-(s:ℝ)) • u 1+(s:ℝ) • v 1).re∈Ioo 0 M.M.R.W)∧(((1-(s:ℝ)) • u 1+(s:ℝ) • v 1).im=1)
    constructor
    · rw [Complex.add_re,Complex.real_smul,Complex.real_smul,Complex.re_ofReal_mul,Complex.re_ofReal_mul]
      exact (convex_Ioo _ _) hu1.1 hv1.1 (one_sub_nonneg s) (nonneg s) (sub_add_cancel _ _)
    · rw [Complex.add_im,Complex.real_smul,Complex.real_smul,Complex.im_ofReal_mul,Complex.im_ofReal_mul,hu1.2,hv1.2];ring
  have hAvoid:∀B:Set ℂ,IsCompact B→B⊆Y→∀q∉E,∀ᶠ w in 𝓝 q,w∈E→(k∘H₀) w∉B:=by
    intro B hBc hBY q hqE
    have hN(i:ι):Bᶜ∈𝓝ˢ (K i):=hBc.isClosed.isOpen_compl.mem_nhdsSet.mpr
      (fun z hz hzB=>disjoint_left.mp (hKY i) hz (hBY hzB))
    have hEnd:q.2=0∨q.2=1:=by
      rcases eq_or_lt_of_le q.2.2.1 with he|hp
      · exact Or.inl (Subtype.ext he.symm)
      rcases eq_or_lt_of_le q.2.2.2 with he|hp'
      · exact Or.inr (Subtype.ext he)
      exact False.elim (hqE ⟨hp,hp'⟩)
    rcases hEnd with e|e
    · have hq: H₀ q=((H₀ (q.1,0)).re:ℂ):=by
        rw [show q=(q.1,0) from Prod.ext rfl e]
        apply Complex.ext <;> simp [(h0 q.1).2]
      have hL:=full_marked_physical_low M (h0 q.1).1 (hN a.e)
      rw [←hq] at hL
      have hPre:=H₀.continuous.continuousAt.tendsto.eventually (eventually_nhdsWithin_iff.mp hL)
      exact hPre.mono (fun w hw he=>hw (hm he))
    · have hq:H₀ q=((H₀ (q.1,1)).re:ℂ)+Complex.I:=by
        rw [show q=(q.1,1) from Prod.ext rfl e]
        apply Complex.ext <;> simp [(h1 q.1).2]
      have hL:=full_marked_physical_high M (h1 q.1).1 (hN a.f)
      rw [←hq] at hL
      have hPre:=H₀.continuous.continuousAt.tendsto.eventually (eventually_nhdsWithin_iff.mp hL)
      exact hPre.mono (fun w hw he=>hw (hm he))
  obtain ⟨F,hF,hRel⟩:=actual_open_square_compact_avoidance (hk.continuousOn.comp H₀.continuous.continuousOn hm) (km.comp hm) hAvoid
  refine ⟨F,hF,?_,?_⟩
  · intro t;rw [hRel];simp [k,H₀]
  · intro t;rw [hRel];simp [k,H₀]

end GeneralMultibrot.ActualALFullRectangleProperSlide
