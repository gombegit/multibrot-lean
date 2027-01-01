/-
Private general-degree Multibrot AL6.6. Starting at ANY point of
an actual low annular strip sector, obtain a continuously landed
physical tail to the actual compact flower and its true lower
ideal endpoint in the chosen global lift. The selected landing
is from square-integrable actual radial leaves. No global LC or
landing of an arbitrary boundary direction is assumed.
-/
module
public import GeneralMultibrot.CanonicalActualRadialCollarLift
public import GeneralMultibrot.CanonicalActualProperPhysicalCompletion
public import GeneralMultibrot.CanonicalActualGapMarkedClass

@[expose] public section
open Set Filter Topology Metric Function Complex unitInterval Bornology
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalStripAutomorphism (convex_S)
noncomputable section
namespace GeneralMultibrot.CanonicalActualCutFreeLowerTail
set_option maxHeartbeats 2200000

/-- Genuine low physical tail inside one actual allowed annular
angular interval, with the same chosen global cover lift. -/
theorem actual_cut_free_lower_tail {X Y K D:Set ℂ}{P Q:ℂ→ℂ}{h k:ℝ}
    (A:AF X (𝓝ˢ K) P h)(hXb:IsBounded X)(hK:IsClosed K)
    (E:EndTransport P Q id h k){z:ℂ}(hz:z∈S h){a b:ℝ}
    (hab:a<b)(hb:b≤a+1)(hzR:z.re∈Ioo a b)
    (hAvoid:∀w∈S h,w.re∈Ioo a b→P w∈D):
    ∃x∈Ioo a b,∃p∈K,∃α:Path (E.k x:ℂ) (E.T z),∃β:Path p (P z),
      ∀t:I,0<t→α t∈S k∧β t∈D∧Q (α t)=β t:=by
  obtain ⟨x,hx,_,p,hLand⟩:=actual_accessible_ordinary_mark A hXb hab hb (Bad:=∅) finite_empty
  let w:ℂ:=(x:ℂ)+(z.im:ℂ)*Complex.I
  have hw:w∈S h:=by simpa [S,w] using hz
  have hwR:w.re∈Ioo a b:=by simpa [w] using hx
  let L:=S h ∩ re ⁻¹' Ioo a b
  have hLc:Convex ℝ L:=(convex_S h).inter ((convex_Ioo a b).linear_preimage reLm)
  let γ:Path (x:ℂ) z:=(Path.segment (x:ℂ) w).trans (Path.segment w z)
  have hFirst(t:I):Path.segment (x:ℂ) w t=(x:ℂ)+(((t:ℝ)*z.im:ℝ):ℂ)*Complex.I:=by
    simp [Path.segment_apply,AffineMap.lineMap_apply_module',Complex.real_smul,w] <;> push_cast <;> ring
  have hγ(t:I)(ht:0<t):γ t∈L:=by
    change ((Path.segment (x:ℂ) w).trans (Path.segment w z)) t∈L
    rw [Path.trans_apply]
    split_ifs with he
    · rw [hFirst]
      simp only [L,mem_inter_iff,mem_preimage,S,mem_setOf_eq,Complex.add_im,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,Complex.I_re,Complex.I_im,zero_mul,mul_zero,mul_one,zero_add,add_zero,Complex.add_re,Complex.mul_re,sub_self]
      change ((0:ℝ)<2*(t:ℝ)*z.im∧2*(t:ℝ)*z.im<h)∧x∈Ioo a b
      have hT:0<(t:ℝ):=ht
      have hU:2*(t:ℝ)≤1:=by linarith
      exact ⟨⟨mul_pos (by positivity) hz.1,(mul_le_of_le_one_left hz.1.le hU).trans_lt hz.2⟩,hx⟩
    · exact hLc.segment_subset ⟨hw,hwR⟩ ⟨hz,hzR⟩ (by rw [←Path.range_segment];exact mem_range_self _)
  let g:ℝ→ℂ:=γ.extend
  have gc:Continuous g:=γ.continuous_extend
  have gm:MapsTo g (Ioo 0 1) (S h):=by
    intro t ht;change γ.extend t∈S h;rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩]
    exact (hγ _ ht.1).1
  have gD:MapsTo (P∘g) (Ioo 0 1) D:=by
    intro t ht;change P (γ.extend t)∈D;rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩]
    exact hAvoid _ (hγ _ ht.1).1 (hγ _ ht.1).2
  have hg0:Tendsto g (𝓝[>] (0:ℝ)) (𝓝[S h] (x:ℂ)):=by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa [g,Path.extend_zero] using gc.continuousAt.tendsto.mono_left (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)
    · filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht using gm ht
  have hg1:Tendsto g (𝓝[<] (1:ℝ)) (𝓝[S h] z):=by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa [g,Path.extend_one] using gc.continuousAt.tendsto.mono_left (show 𝓝[<] (1:ℝ)≤𝓝 1 from nhdsWithin_le_nhds)
    · filter_upwards [Ioo_mem_nhdsLT one_pos] with t ht using gm ht
  let scale:ℝ→ℝ:=fun t=>2*t*z.im
  have hScale:Tendsto scale (𝓝[>] (0:ℝ)) (𝓝[>] 0):=by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have hc:Continuous scale:=by fun_prop
      simpa [scale] using hc.continuousAt.tendsto.mono_left (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact mul_pos (mul_pos two_pos ht) hz.1
  have hPG0:Tendsto (P∘g) (𝓝[>] (0:ℝ)) (𝓝 p):=by
    refine (hLand.comp hScale).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1/2 by norm_num)] with t ht
    change P ((x:ℂ)+(scale t:ℂ)*Complex.I)=P (γ.extend t)
    change P _=P (((Path.segment (x:ℂ) w).trans (Path.segment w z)).extend t)
    rw [Path.extend_trans_of_le_half _ _ ht.2.le,Path.extend_apply _ (show 2*t∈Icc (0:ℝ) 1 from ⟨by linarith [ht.1],by linarith [ht.2]⟩),hFirst]
  have hPG1:Tendsto (P∘g) (𝓝[<] (1:ℝ)) (𝓝 (P z)):=(A.diff.continuousOn z hz).tendsto.comp hg1
  have hTG0:Tendsto (E.T∘g) (𝓝[>] (0:ℝ)) (𝓝 (E.k x:ℂ)) := (E.low x).comp hg0
  have hTG1:Tendsto (E.T∘g) (𝓝[<] (1:ℝ)) (𝓝 (E.T z)):=(E.d.continuousOn z hz).tendsto.comp hg1
  have hPGc:ContinuousOn (P∘g) (Ioo 0 1):=A.diff.continuousOn.comp gc.continuousOn gm
  have hTGc:ContinuousOn (E.T∘g) (Ioo 0 1):=E.d.continuousOn.comp gc.continuousOn gm
  let α:=Path.ofContinuousOnIoo one_pos hTGc hTG0 hTG1
  let β:=Path.ofContinuousOnIoo one_pos hPGc hPG0 hPG1
  have hα(t:I)(ht:0<t):α t=E.T (γ t):=by
    rcases lt_or_eq_of_le t.2.2 with h|he
    · have he':=Path.ofContinuousOnIoo_apply_of_mem_Ioo (show (0:ℝ)<1 from one_pos) hTGc hTG0 hTG1 (show t∈Ioo (0:I) 1 from ⟨ht,h⟩)
      simpa [α,g,AffineMap.lineMap_apply_ring,Path.extend_apply _ t.2] using he'
    · have he':t=1:=Subtype.ext he;subst t;simp [α]
  have hβ(t:I)(ht:0<t):β t=P (γ t):=by
    rcases lt_or_eq_of_le t.2.2 with h|he
    · have he':=Path.ofContinuousOnIoo_apply_of_mem_Ioo (show (0:ℝ)<1 from one_pos) hPGc hPG0 hPG1 (show t∈Ioo (0:I) 1 from ⟨ht,h⟩)
      simpa [β,g,AffineMap.lineMap_apply_ring,Path.extend_apply _ t.2] using he'
    · have he':t=1:=Subtype.ext he;subst t;simp [β]
  let ζ:ProperIdealPath h 0 z.im univ univ:=⟨γ.toContinuousMap,fun t ht=>(hγ t ht.1).1,
    ⟨mem_univ _,by change (γ 0).im=0;rw [γ.source];simp⟩,⟨mem_univ _,by change (γ 1).im=z.im;rw [γ.target]⟩⟩
  have hp:p∈K:=by
    have hL:=actual_proper_inner_completion_on_hole hK A ζ β.toContinuousMap (fun t ht=>hβ t ht.1)
    simpa [β] using hL
  refine ⟨x,hx,p,hp,α,β,?_⟩
  intro t ht
  rw [hα t ht,hβ t ht]
  exact ⟨E.m (hγ t ht).1,hAvoid _ (hγ t ht).1 (hγ t ht).2,E.c _ (hγ t ht).1⟩

end GeneralMultibrot.CanonicalActualCutFreeLowerTail
