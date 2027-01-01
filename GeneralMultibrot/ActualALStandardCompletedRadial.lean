/- The genuine physical CutCell radial standard line as
a completed continuous simple path, with exact lower
compact endpoint and exact chosen gate cap. No extension
of the entire Julia boundary is invoked.
Recovered source pending fresh kernel checking. -/
module
public import GeneralMultibrot.ActualCutCellSetup
public import GeneralMultibrot.ActualALPeriodicPairStep

@[expose] public section
open Set Filter Topology Function Complex unitInterval
open GeneralMultibrot GeneralMultibrot.ActualCutCellSetup
open GeneralMultibrot.AnnularTurnLift GeneralMultibrot.BoundedCoverWidth
open GeneralMultibrot.CanonicalFullContinuum
noncomputable section
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 2000000

theorem actual_AL_completed_standard_radial {d:ℕ}{hd:2≤d}{c:ℂ}{X Ω K:Set ℂ}{H:ℝ}
    (C:CutCell hd c X Ω K H)(j:Fin C.m){Y:Set ℂ}
    (hSub:(Ω \ K)⊆Y)(hLow:C.lower j∉Y)(hHigh:C.Q (C.r j)∉Y)
    (hne:C.lower j≠C.Q (C.r j)):
    ∃γ:Path (C.lower j) (C.Q (C.r j)),Injective γ∧
      (∀t∈Ioo (0:I) 1,γ t=C.R (((C.h*(t:ℝ)):ℂ)+(C.r j:ℂ)*Complex.I))∧
      (∀t∈Ioo (0:I) 1,γ t∈(Ω \ K))∧
      γ '' Ioo (0:I) 1=C.R '' cutStrip C.h (C.r j):=by
  let p:ℝ→ℂ:=fun t=>((C.h*t:ℝ):ℂ)+(C.r j:ℂ)*Complex.I
  have pc:Continuous p:=by dsimp[p];fun_prop
  have pm:MapsTo p (Ioo (0:ℝ) 1) (verticalStrip C.h):=by
    intro t ht;change 0<(p t).re∧(p t).re<C.h
    simp [p]
    exact ⟨mul_pos C.ann.pos ht.1,by nlinarith[mul_pos C.ann.pos (sub_pos.mpr ht.2)]⟩
  have p0:Tendsto (fun t:ℝ=>C.h*t) (𝓝[>] (0:ℝ)) (𝓝[>] 0):=by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using ((show Continuous (fun t:ℝ=>C.h*t) by fun_prop).tendsto (0:ℝ)).mono_left
        (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact mul_pos C.ann.pos ht
  have h0:Tendsto (C.R∘p) (𝓝[>] (0:ℝ)) (𝓝 (C.lower j)):=(C.lowerLimit j).comp p0
  have p1:Tendsto p (𝓝[<] (1:ℝ)) (𝓝[verticalStrip C.h] ((C.h:ℂ)+(C.r j:ℂ)*Complex.I)):=by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa [p] using pc.continuousAt.tendsto.mono_left (show 𝓝[<] (1:ℝ)≤𝓝 1 from nhdsWithin_le_nhds)
    · filter_upwards [Ioo_mem_nhdsLT one_pos] with t ht using pm ht
  have h1:Tendsto (C.R∘p) (𝓝[<] (1:ℝ)) (𝓝 (C.Q (C.r j))):=(C.Qlimit _).comp p1
  have hC:ContinuousOn (C.R∘p) (Ioo 0 1):=C.ann.holo.continuousOn.comp pc.continuousOn pm
  let γ:=Path.ofContinuousOnIoo one_pos hC h0 h1
  have hγ:∀t∈Ioo (0:I) 1,γ t=C.R (p t):=by
    intro t ht
    simpa [γ,AffineMap.lineMap_apply_ring] using Path.ofContinuousOnIoo_apply_of_mem_Ioo one_pos hC h0 h1 ht
  have hY:∀t∈Ioo (0:I) 1,γ t∈(Ω \ K):=by intro t ht;rw [hγ t ht];exact C.ann.maps (pm ht)
  have hI:InjOn γ (Ioo (0:I) 1):=by
    intro s hs t ht he
    obtain ⟨n,hn⟩:=C.fibers _ (pm hs) _ (pm ht) (by simpa [hγ s hs,hγ t ht] using he)
    have hR:=congrArg Complex.re hn
    simp [p] at hR
    exact Subtype.ext (hR.resolve_right C.ann.pos.ne').symm
  refine ⟨γ,actual_AL_full_injective_gap γ hLow hHigh hne (fun t ht=>hSub (hY t ht)) hI,(by simpa [p] using hγ),hY,?_⟩
  ext z
  constructor
  · rintro ⟨t,ht,rfl⟩
    rw [hγ t ht]
    exact ⟨p t,⟨pm ht,by simp [p]⟩,rfl⟩
  · rintro ⟨w,hw,rfl⟩
    let t:ℝ:=w.re/C.h
    have ht:t∈Ioo (0:ℝ) 1:=⟨div_pos hw.1.1 C.ann.pos,(div_lt_one C.ann.pos).2 hw.1.2⟩
    have he:p t=w:=by apply Complex.ext <;> simp [p,t,hw.2, mul_div_cancel₀ _ C.ann.pos.ne']
    exact ⟨⟨t,ht.1.le,ht.2.le⟩,ht,by rw [hγ _ ht,he]⟩

end GeneralMultibrot.ActualALMeasuredSelection
