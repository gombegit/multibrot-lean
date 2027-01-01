/- Private general-degree Multibrot AL6.3. Exact actual ordinary
fan-side membership at both contacts of a nontrivial essential
fine gap. The original physical completed path and reflected
lower/far limits determine the precise translated fan block.
Thus each endpoint rectangle for fixed-end replacement follows
from genuine physical fan geometry and the SAME marked side,
not from a guessed fan coordinate. -/
module
public import GeneralMultibrot.CanonicalActualALEssentialGapCollars
public import GeneralMultibrot.CanonicalActualHopMarkCount

@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalActualHopMarkCount
open GeneralMultibrot.ExteriorWinding (exterior)
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
set_option maxHeartbeats 2300000

/-- True physical ordinary direction at the first endpoint of ANY
proper gap, whether lower-lower or lower-upper. -/
theorem actual_gap_initial_physical_phase {θ P:ℂ→ℂ}{h e:ℝ}(R:ReflectedOrdinaryEnd θ P h)
    {J K:Set ℝ}(α:ProperIdealPath h 0 e J K){p q:ℂ}(γ:Path p q)
    (hγ:∀t∈Ioo (0:I) 1,P (α.path t)=γ t):
    Tendsto (θ∘γ.extend) (𝓝[>] (0:ℝ)) (𝓝 (R.axisPhase (α.path 0).re)):=by
  refine ((actual_reflected_general_phase R _).comp (actual_proper_lower_start_limit α)).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
  change θ (P ((actualProperPath α).extend t))=θ (γ.extend t)
  rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩,Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩]
  exact congrArg θ (hγ ⟨t,ht.1.le,ht.2.le⟩ ht)

/-- True far endpoint physical ordinary direction using the
actual terminal-end cover transition. No extension of physical
boundary parametrizations is presumed. -/
theorem actual_gap_terminal_physical_phase {θ P P' T:ℂ→ℂ}{h j e:ℝ}(R:ReflectedOrdinaryEnd θ P' j)
    {J K:Set ℝ}(α:ProperIdealPath h 0 e J K){p q:ℂ}(γ:Path p q)
    (hγ:∀t∈Ioo (0:I) 1,P (α.path t)=γ t)
    (hProj:∀z∈S h,P' (T z)=P z){x:ℝ}
    (hLim:Tendsto (T∘(actualProperPath α).extend) (𝓝[<] (1:ℝ)) (𝓝[S j] (x:ℂ))):
    Tendsto (θ∘γ.extend) (𝓝[<] (1:ℝ)) (𝓝 (R.axisPhase x)):=by
  refine ((actual_reflected_general_phase R _).comp hLim).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT one_pos] with t ht
  change θ (P' (T ((actualProperPath α).extend t)))=θ (γ.extend t)
  rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩,Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩]
  change θ (P' (T (α.path ⟨t,ht.1.le,ht.2.le⟩)))=θ (γ ⟨t,ht.1.le,ht.2.le⟩)
  rw [hProj _ (α.interior _ ht),hγ _ ht]

/-- Entire fan contact phase and same real marked side imply the
required avoiding low rectangle, even when the original gap
leaves the fan sector between its two endpoints. -/
theorem actual_AL_essential_contact_physical_fan_collar {d:ℕ}(hd:2≤d){c p:ℂ}
    {K M U Y D:Set ℂ}{φ θ P:ℂ→ℂ}{h:ℝ}
    (E:ExteriorPair K φ θ)(hKF:K⊆filledJuliaSet d c)(hYK:Y⊆Kᶜ)(A:AF Y (𝓝ˢ K) P h)
    (R:ReflectedOrdinaryEnd θ P h)(I₀:PhysicalFanInterval hd c K M U (φ:=φ) R p)
    {ε H:ℝ}(hε:0<ε)(hH:0<H)
    (hD:∀w∈exterior,‖w‖<Real.exp ε → φ w∈U → greenPotential d c (φ w)<H → φ w∈D)
    (γ:ℝ→ℂ)(hγ:Continuous γ)(hγ0:γ 0∈U)(hγNe:γ 0≠p)(hOut:∀t∈Ioc 0 1,γ t∈Kᶜ)
    {a b x y:ℝ}(hFree:Disjoint (actualRealRayMarks hd c M R) (Ioo a b))
    (hx:x∈Ioo a b)(hy:y∈Ioo a b)
    (hLim:Tendsto (θ∘γ) (𝓝[>] (0:ℝ)) (𝓝 (R.axisPhase x))):
    ∃l u τ:ℝ,0<τ∧x∈Ioo l u∧y∈Ioo l u∧∀z∈S h,z∈lowRect l u τ → P z∈D:=by
  obtain ⟨n,hn⟩:=I₀.landed γ hγ hγ0 hγNe hOut x hLim
  exact actual_AL_same_marked_fan_side_collar hd E hKF hYK A R I₀ hε hH hD hFree hx hy hn

/-- Real-parameter contraction to the initial/terminal positive
tail, used only to expose a genuine landed access curve. -/
lemma actual_gap_half_tail_filters :
    Tendsto (fun t:ℝ=>t/2) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ))∧
      Tendsto (fun t:ℝ=>1-t/2) (𝓝[>] (0:ℝ)) (𝓝[<] (1:ℝ)):=by
  constructor
  · refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (continuous_id.div_const (2:ℝ)).continuousAt.tendsto.mono_left (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)
    · filter_upwards [self_mem_nhdsWithin] with t ht;exact div_pos ht two_pos
  · refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have hc:Continuous (fun t:ℝ=>1-t/2):=by fun_prop
      have he:= (hc.tendsto (0:ℝ)).mono_left (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)
      simpa using he
    · filter_upwards [self_mem_nhdsWithin] with t ht;exact sub_lt_self _ (div_pos ht two_pos)

/-- Actual initial contact of the original essential gap at a
nonperiodic fan. Its same-side replacement's new initial mark
can be any genuine coordinate in that exact marked interval. -/
theorem actual_AL_essential_initial_fan_collar {d:ℕ}(hd:2≤d){c p:ℂ}
    {K M U Y D:Set ℂ}{φ θ P:ℂ→ℂ}{h e:ℝ}
    (E:ExteriorPair K φ θ)(hKF:K⊆filledJuliaSet d c)(hYK:Y⊆Kᶜ)(A:AF Y (𝓝ˢ K) P h)
    (R:ReflectedOrdinaryEnd θ P h)(I₀:PhysicalFanInterval hd c K M U (φ:=φ) R p)
    {ε H:ℝ}(hε:0<ε)(hH:0<H)
    (hD:∀w∈exterior,‖w‖<Real.exp ε → φ w∈U → greenPotential d c (φ w)<H → φ w∈D)
    {J L:Set ℝ}(α:ProperIdealPath h 0 e J L){s t:ℂ}(γ:Path s t)
    (hγ:∀v∈Ioo (0:I) 1,P (α.path v)=γ v)(hs:s∈U)(hsNe:s≠p)
    {a b y:ℝ}(hFree:Disjoint (actualRealRayMarks hd c M R) (Ioo a b))
    (hx:(α.path 0).re∈Ioo a b)(hy:y∈Ioo a b):
    ∃l u τ:ℝ,0<τ∧(α.path 0).re∈Ioo l u∧y∈Ioo l u∧∀z∈S h,z∈lowRect l u τ → P z∈D:=by
  let g:ℝ→ℂ:=fun v=>γ.extend (v/2)
  have gc:Continuous g:=γ.continuous_extend.comp (continuous_id.div_const _)
  have g0:g 0=s:=by simp[g]
  have gOut(v:ℝ)(hv:v∈Ioc (0:ℝ) 1):g v∈Kᶜ:=by
    have hv':v/2∈Ioo (0:ℝ) 1:=⟨by linarith[hv.1],by linarith[hv.2]⟩
    change γ.extend (v/2)∈Kᶜ
    rw [Path.extend_apply _ ⟨hv'.1.le,hv'.2.le⟩,←hγ _ hv']
    exact hYK (A.maps (α.interior _ hv'))
  have hPhase:Tendsto (θ∘g) (𝓝[>] (0:ℝ)) (𝓝 (R.axisPhase (α.path 0).re)):=
    (actual_gap_initial_physical_phase R α γ hγ).comp actual_gap_half_tail_filters.1
  exact actual_AL_essential_contact_physical_fan_collar hd E hKF hYK A R I₀ hε hH hD g gc
    (g0.symm ▸ hs) (g0.symm ▸ hsNe) gOut hFree hx hy hPhase

/-- Terminal nonperiodic fan contact, with the actual second-end
ordinary limit of the original proper fine gap. The replacement's
terminal coordinate comes from the same actual marked side. -/
theorem actual_AL_essential_terminal_fan_collar {d:ℕ}(hd:2≤d){c p:ℂ}
    {K M U Y D:Set ℂ}{φ θ P P' T:ℂ→ℂ}{h j e:ℝ}
    (E:ExteriorPair K φ θ)(hKF:K⊆filledJuliaSet d c)(hYK:Y⊆Kᶜ)(A:AF Y (𝓝ˢ K) P' j)
    (R:ReflectedOrdinaryEnd θ P' j)(I₀:PhysicalFanInterval hd c K M U (φ:=φ) R p)
    {ε H:ℝ}(hε:0<ε)(hH:0<H)
    (hD:∀w∈exterior,‖w‖<Real.exp ε → φ w∈U → greenPotential d c (φ w)<H → φ w∈D)
    {J L:Set ℝ}(α:ProperIdealPath h 0 e J L){s t:ℂ}(γ:Path s t)
    (hγ:∀v∈Ioo (0:I) 1,P (α.path v)=γ v)(ht:t∈U)(htNe:t≠p)
    (hProj:∀z∈S h,P' (T z)=P z)(hMap:MapsTo T (S h) (S j))
    {a b x y:ℝ}(hFree:Disjoint (actualRealRayMarks hd c M R) (Ioo a b))
    (hx:x∈Ioo a b)(hy:y∈Ioo a b)
    (hLim:Tendsto (T∘(actualProperPath α).extend) (𝓝[<] (1:ℝ)) (𝓝[S j] (x:ℂ))):
    ∃l u τ:ℝ,0<τ∧x∈Ioo l u∧y∈Ioo l u∧∀z∈S j,z∈lowRect l u τ → P' z∈D:=by
  let g:ℝ→ℂ:=fun v=>γ.extend (1-v/2)
  have gc:Continuous g:=γ.continuous_extend.comp (continuous_const.sub (continuous_id.div_const _))
  have g0:g 0=t:=by simp[g]
  have gOut(v:ℝ)(hv:v∈Ioc (0:ℝ) 1):g v∈Kᶜ:=by
    have hv':1-v/2∈Ioo (0:ℝ) 1:=⟨by linarith[hv.2],by linarith[hv.1]⟩
    change γ.extend (1-v/2)∈Kᶜ
    rw [Path.extend_apply _ ⟨hv'.1.le,hv'.2.le⟩,←hγ _ hv',←hProj _ (α.interior _ hv')]
    exact hYK (A.maps (hMap (α.interior _ hv')))
  have hPhase:Tendsto (θ∘g) (𝓝[>] (0:ℝ)) (𝓝 (R.axisPhase x)):=
    (actual_gap_terminal_physical_phase R α γ hγ hProj hLim).comp actual_gap_half_tail_filters.2
  exact actual_AL_essential_contact_physical_fan_collar hd E hKF hYK A R I₀ hε hH hD g gc
    (g0.symm ▸ ht) (g0.symm ▸ htNe) gOut hFree hx hy hPhase

end GeneralMultibrot.CanonicalFullContinuum
