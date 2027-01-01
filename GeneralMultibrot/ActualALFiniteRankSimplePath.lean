/- Initial avoiding vertical can be chosen genuinely simple
with a finite crossing rank. Keep its real endpoint tails
off the closed actual old cut set, replace only the compact
middle by the checked finite-crossing representative in its
actual open avoiding domain, and erase loops within the same
physical path image. No generic-position assumption on an
arbitrary analytic curve is used.
Reconstructed source pending fresh verification. -/
module
public import GeneralMultibrot.CanonicalActualOldCutPaths
public import GeneralMultibrot.PrimitivePathArcs

@[expose] public section
open Set Filter Topology Complex Function unitInterval Metric
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.ActualOldStarMarks
noncomputable section
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 3600000

theorem actual_AL_arc_of_completed_path {p q:ℂ}(γ:Path p q)(hpq:p≠q):
    ∃δ:Path p q,Injective δ∧range δ⊆range γ:=by
  have hJoin:JoinedIn (range γ) p q:=⟨γ,fun t=>mem_range_self t⟩
  obtain ⟨W,hW,ω,a,b,hab,hω,hI,h0,h1,hImage⟩:=GeneralMultibrot.PrimitivePathArcs.arc_of_path hJoin
  have hab':a<b:=lt_of_le_of_ne hab (fun he=>hpq (h0.symm.trans (he.symm ▸ h1)))
  let u:I→ℝ:=fun t=>a+(b-a)*(t:ℝ)
  have hU:∀t:I,u t∈Icc a b:=by
    intro t;constructor <;> dsimp [u]
    · nlinarith [mul_nonneg (sub_nonneg.mpr hab) t.property.1]
    · nlinarith [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr t.property.2)]
  have huc:Continuous u:=by dsimp [u];fun_prop
  let δ:Path p q:=⟨⟨ω∘u,hω.comp_continuous huc hU⟩,
    by change ω (u 0)=p;simpa [u] using h0,
    by
      change ω (u 1)=q
      have hh:u 1=b:=by simp [u]
      rw [hh,h1]⟩
  refine ⟨δ,?_,?_⟩
  · intro s t he
    have he':u s=u t:=hI (hU s) (hU t) he
    apply Subtype.ext
    dsimp [u] at he'
    have hh:(b-a)*(s:ℝ)=(b-a)*(t:ℝ):=by linarith
    exact mul_left_cancel₀ (sub_ne_zero.mpr hab'.ne') hh
  · rintro z ⟨t,rfl⟩
    exact hW (hImage ▸ mem_image_of_mem ω (hU t))

/-- A closed cut with both completed endpoints off it is absent
through two actual positive-length endpoint tails. -/
theorem actual_AL_endpoint_cut_tails {p q:ℂ}(γ:Path p q){T:Set ℂ}(hT:IsClosed T)
    (hp:p∉T)(hq:q∉T):
    ∃s t:I,0<s∧s<t∧t<1∧(∀v∈Icc (0:I) s,γ v∉T)∧∀v∈Icc t 1,γ v∉T:=by
  have hN0:γ⁻¹'Tᶜ∈𝓝 (0:I):=γ.continuous.continuousAt.preimage_mem_nhds
    (hT.isOpen_compl.mem_nhds (by rw [γ.source];exact hp))
  have hN1:γ⁻¹'Tᶜ∈𝓝 (1:I):=γ.continuous.continuousAt.preimage_mem_nhds
    (hT.isOpen_compl.mem_nhds (by rw [γ.target];exact hq))
  obtain ⟨ε,hε,hεN⟩:=Metric.mem_nhds_iff.1 hN0
  obtain ⟨δ,hδ,hδN⟩:=Metric.mem_nhds_iff.1 hN1
  let e:=min (min ε δ) 1/4
  have he:0<e:=div_pos (lt_min (lt_min hε hδ) zero_lt_one) (by norm_num)
  have he4:e≤1/4:=div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  have heε:e<ε:=by
    have hh:min (min ε δ) (1:ℝ)≤ε:=(min_le_left _ _).trans (min_le_left _ _)
    dsimp [e];linarith
  have heδ:e<δ:=by
    have hh:min (min ε δ) (1:ℝ)≤δ:=(min_le_left _ _).trans (min_le_right _ _)
    dsimp [e];linarith
  let s:I:=⟨e,he.le,by linarith⟩
  let t:I:=⟨1-e,by linarith,by linarith⟩
  refine ⟨s,t,he,by change e<1-e;linarith,by change 1-e<1;linarith,?_,?_⟩
  · intro v hv
    apply hεN
    change dist (v:ℝ) 0<ε
    rw [Real.dist_eq,sub_zero,abs_of_nonneg v.property.1]
    exact (show (v:ℝ)≤e from hv.2).trans_lt heε
  · intro v hv
    apply hδN
    change dist (v:ℝ) 1<δ
    rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr v.property.2)]
    linarith [show 1-e≤(v:ℝ) from hv.1]

/-- The desired true finite-rank vertical in the literal
open avoiding domain, with its original physical endpoints. -/
theorem actual_AL_simple_finite_cut_path {d:ℕ}(hd:2≤d){c:ℂ}(hc:c∈multibrotSet d)
    {X U:Set ℂ}(hX:X.Finite)
    (hRep:∀x∈X,∃p,ExactPeriodicPoint d c x p∧1<‖cycleMultiplier d c x p‖)
    (hU:IsOpen U)(hUX:Disjoint U X){p q:ℂ}(γ:Path p q)(hpq:p≠q)
    (hγ:∀t∈Ioo (0:I) 1,γ t∈U)
    (hp:p∉oldCuts d hd c X)(hq:q∉oldCuts d hd c X):
    ∃δ:Path p q,Injective δ∧(∀t∈Ioo (0:I) 1,δ t∈U)∧
      ∃B:Finset I,∀t,t∈B↔δ t∈oldCuts d hd c X:=by
  classical
  let T:=oldCuts d hd c X
  obtain ⟨s,t,hs,hst,ht,hStart,hFinish⟩:=actual_AL_endpoint_cut_tails γ (oldCuts_isClosed hd hc hX hRep) hp hq
  have hsU:γ s∈U:=hγ s ⟨hs,hst.trans ht⟩
  have htU:γ t∈U:=hγ t ⟨hs.trans hst,ht⟩
  let a:U:=⟨γ s,hsU⟩
  let b:U:=⟨γ t,htU⟩
  let μ₀:=γ.subpath s t
  have hμ₀:∀v:I,μ₀ v∈U:=by
    intro v
    have hv:μ₀ v∈range (γ.subpath s t):=mem_range_self v
    rw [Path.range_subpath_of_le _ _ _ hst.le] at hv
    obtain ⟨w,hw,he⟩:=hv
    rw[←he]
    exact hγ w ⟨hs.trans_le hw.1,hw.2.trans_lt ht⟩
  let μ:Path a b:=⟨⟨fun v=>⟨μ₀ v,hμ₀ v⟩,μ₀.continuous.subtype_mk _⟩,
    Subtype.ext μ₀.source,Subtype.ext μ₀.target⟩
  have ha:(a:ℂ)∉T:=hStart s ⟨unitInterval.nonneg s,le_rfl⟩
  obtain ⟨ν,_,B,hB⟩:=actual_finite_old_star_crossing_path hd hc hX hRep hU hUX μ ha
  let μ₁:Path (γ s) (γ t):=ν.map continuous_subtype_val
  let μ₂:Path p (γ s):=(γ.subpath 0 s).cast γ.source.symm rfl
  let μ₃:Path (γ t) q:=(γ.subpath t 1).cast rfl γ.target.symm
  let ω:=μ₂.trans (μ₁.trans μ₃)
  have hPieces(v:I):(∃w,ω v=μ₂ w)∨(∃w,ω v=μ₁ w)∨∃w,ω v=μ₃ w:=by
    rcases GeneralMultibrot.PrimitivePathArcs.trans_mem μ₂ (μ₁.trans μ₃) v with h|⟨w,hw⟩
    · exact Or.inl h
    · rcases GeneralMultibrot.PrimitivePathArcs.trans_mem μ₁ μ₃ w with ⟨x,hx⟩|⟨x,hx⟩
      · exact Or.inr (Or.inl ⟨x,hw.trans hx⟩)
      · exact Or.inr (Or.inr ⟨x,hw.trans hx⟩)
  have hpRange:∀v:I,∃w∈Icc (0:I) s,μ₂ v=γ w:=by
    intro v;have h:μ₂ v∈range (γ.subpath 0 s):=⟨v,rfl⟩
    rw [Path.range_subpath_of_le _ _ _ (unitInterval.nonneg s)] at h
    exact h.imp fun w hw=>⟨hw.1,hw.2.symm⟩
  have hqRange:∀v:I,∃w∈Icc t 1,μ₃ v=γ w:=by
    intro v;have h:μ₃ v∈range (γ.subpath t 1):=⟨v,rfl⟩
    rw [Path.range_subpath_of_le _ _ _ (unitInterval.le_one t)] at h
    exact h.imp fun w hw=>⟨hw.1,hw.2.symm⟩
  have hRange:range ω⊆U∪{p,q}:=by
    rintro z ⟨v,rfl⟩
    rcases hPieces v with ⟨w,hw⟩|⟨w,hw⟩|⟨w,hw⟩
    · obtain ⟨u,hu,hu'⟩:=hpRange w
      rw [hw,hu']
      by_cases he:u=0
      · right;rw [he,γ.source];simp
      · left;exact hγ u ⟨lt_of_le_of_ne hu.1 (Ne.symm he),hu.2.trans_lt (hst.trans ht)⟩
    · left;rw [hw];exact (ν w).property
    · obtain ⟨u,hu,hu'⟩:=hqRange w
      rw [hw,hu']
      by_cases he:u=1
      · right;rw [he,γ.target];simp
      · left;exact hγ u ⟨(hs.trans hst).trans_le hu.1,lt_of_le_of_ne hu.2 he⟩
  have hFin:(range ω∩T).Finite:=by
    refine (B.finite_toSet.image μ₁).subset ?_
    rintro z ⟨⟨v,rfl⟩,hv⟩
    rcases hPieces v with ⟨w,hw⟩|⟨w,hw⟩|⟨w,hw⟩
    · obtain ⟨u,hu,hu'⟩:=hpRange w
      exact False.elim (hStart u hu ((hw.trans hu') ▸ hv))
    · have hwT:((ν w:U):ℂ)∈oldCuts d hd c X:=by
        change μ₁ w∈T
        rw[←hw];exact hv
      exact ⟨w,(hB w).2 hwT,hw.symm⟩
    · obtain ⟨u,hu,hu'⟩:=hqRange w
      exact False.elim (hFinish u hu ((hw.trans hu') ▸ hv))
  obtain ⟨δ,hI,hδRange⟩:=actual_AL_arc_of_completed_path ω hpq
  have hδU:∀v∈Ioo (0:I) 1,δ v∈U:=by
    intro v hv
    rcases hRange (hδRange (mem_range_self v)) with h|h
    · exact h
    · simp only [mem_insert_iff,mem_singleton_iff] at h
      rcases h with he|he
      · exact False.elim (hv.1.ne' (hI (he.trans δ.source.symm)))
      · exact False.elim (hv.2.ne (hI (he.trans δ.target.symm)))
  have hFin':(δ ⁻¹'T).Finite:=by
    apply (hFin.preimage hI.injOn).subset
    intro v hv
    exact ⟨hδRange (mem_range_self v),hv⟩
  exact ⟨δ,hI,hδU,hFin'.toFinset,fun v=>hFin'.mem_toFinset⟩

end GeneralMultibrot.ActualALMeasuredSelection
