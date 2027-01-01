/-
Private general-degree Multibrot. AL6.3 when the physical original
path has no interior nonperiodic contacts and its one fine gap is
essential. Both independently pinned actual endpoint slides are
compatible through the TRUE fine/coarse transition square; one
physical interior point forces global equality. The new avoiding
whole fine inverse representative completes to the same proper
coarse side class, including the genuine far terminal mark.
-/
module
public import GeneralMultibrot.CanonicalActualEssentialPrefixContact

@[expose] public section
open Set Filter Topology Metric Complex Function unitInterval
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalStripAutomorphism (convex_S)
set_option maxHeartbeats 1800000

/-- The actual two inclusion lifts on the two marked fine ends
must commute with the actual coarse transition. Both sides have
the same actual physical projection; uniqueness at a single old
positive point proves the whole square. -/
theorem actual_inclusion_two_end_square {Y : Set ℂ} {M : Filter ℂ}
    {P P' Q Q' T T' R R' U V : ℂ→ℂ} {h j k l : ℝ}
    (B' : AF Y M Q' l)
    (L : Lift P P' h j T T') (C : Lift Q Q' k l R R')
    (Ud : DifferentiableOn ℂ U (S h)) (Um : MapsTo U (S h) (S k))
    (Ue : ∀ z∈S h,Q (U z)=P z)
    (Vd : DifferentiableOn ℂ V (S j)) (Vm : MapsTo V (S j) (S l))
    (Ve : ∀ z∈S j,Q' (V z)=P' z)
    {z₀ : ℂ} (hz₀ : z₀∈S h) (hPin : R (U z₀)=V (T z₀)) :
    ∀ z∈S h,R (U z)=V (T z) :=
  B'.uniq (convex_S h).isPreconnected
    (C.d.continuousOn.comp Ud.continuousOn Um) (Vd.continuousOn.comp L.d.continuousOn L.m)
    (C.m.comp Um)
    (fun z hz=>by
      change Q' (R (U z))=Q' (V (T z))
      rw [C.c _ (Um hz),Ve _ (L.m hz),L.c _ hz,Ue _ hz]) hz₀ hPin

/-- Genuine reverse terminal phase of a proper path from an actual
second-cover proper representative, with exact same physical lift
via the selected transition. -/
theorem actual_second_end_limit_of_reverse {h j l e f : ℝ}
    {J K J' K' : Set ℝ} {T V : ℂ→ℂ}
    (β : ProperIdealPath h 0 e J K) (βrev : ProperIdealPath j 0 f J' K')
    (hEq : ∀ t∈Ioo (0:I) 1,T (β.path t)=βrev.path (unitInterval.symm t))
    {y : ℝ}
    (hy : Tendsto (V∘(actualProperPath βrev).extend) (𝓝[>] (0:ℝ)) (𝓝[S l] (y:ℂ))) :
    Tendsto (V∘T∘(actualProperPath β).extend) (𝓝[<] (1:ℝ)) (𝓝[S l] (y:ℂ)) := by
  let a : ℝ→ℝ := fun t=>1-t
  have a1 : Tendsto a (𝓝[<] (1:ℝ)) (𝓝[>] (0:ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have ac : Continuous a := continuous_const.sub continuous_id
      simpa [a] using (ac.tendsto (1:ℝ)).mono_left
        (show 𝓝[<] (1:ℝ)≤𝓝 1 from nhdsWithin_le_nhds)
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact sub_pos.mpr ht
  refine (hy.comp a1).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT one_pos] with t ht
  have ha : a t∈Ioo (0:ℝ) 1 := ⟨sub_pos.mpr ht.2,sub_lt_self _ ht.1⟩
  change V ((actualProperPath βrev).extend (a t))=V (T ((actualProperPath β).extend t))
  rw [Path.extend_apply _ ⟨ha.1.le,ha.2.le⟩,Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩]
  apply congrArg V
  exact (hEq ⟨t,⟨ht.1.le,ht.2.le⟩⟩ ht).symm

/-- A genuine avoiding whole essential inverse gap with BOTH
periodic endpoint slides becomes an avoiding representative of
precisely the original coarse proper marked class. The terminal
point z is the actual lower deck inverse or actual far inverse
of the second coarse cover. No independently selected endpoint
and no schematic upper boundary identification. -/
theorem actual_whole_essential_avoiding_same_class {Y : Set ℂ} {M : Filter ℂ}
    {P P' Q Q' T T' R R' U V : ℂ→ℂ} {h j k l e f f' : ℝ}
    (B' : AF Y M Q' l)
    (L : Lift P P' h j T T') (C : Lift Q Q' k l R R')
    (Ud : DifferentiableOn ℂ U (S h)) (Um : MapsTo U (S h) (S k))
    (Ue : ∀ z∈S h,Q (U z)=P z)
    (Vd : DifferentiableOn ℂ V (S j)) (Vm : MapsTo V (S j) (S l))
    (Ve : ∀ z∈S j,Q' (V z)=P' z)
    {z₀ : ℂ} (hz₀ : z₀∈S h) (hPin : R (U z₀)=V (T z₀))
    {J K J' K' J'' K'' : Set ℝ} (hJ : Convex ℝ J) (hK : Convex ℝ K)
    (original : ProperIdealPath k 0 f J K)
    (β : ProperIdealPath h 0 e J' K') (βrev : ProperIdealPath j 0 f' J'' K'')
    (hEq : ∀ t∈Ioo (0:I) 1,T (β.path t)=βrev.path (unitInterval.symm t))
    {x y : ℝ} {z : ℂ}
    (hx : x∈J) (hz : z.re∈K∧z.im=f)
    (hStart : Tendsto (U∘(actualProperPath β).extend) (𝓝[>] (0:ℝ)) (𝓝[S k] (x:ℂ)))
    (hRev : Tendsto (V∘(actualProperPath βrev).extend) (𝓝[>] (0:ℝ)) (𝓝[S l] (y:ℂ)))
    (hR : Tendsto R' (𝓝[S l] (y:ℂ)) (𝓝 z))
    {D : Set ℂ} (hβ : ∀ t∈Ioo (0:I) 1,P (β.path t)∈D) :
    ∃ γ : ProperIdealPath k 0 f J K,(∀ t∈Ioo (0:I) 1,Q (γ.path t)∈D)∧
      ∃ H : C(I×I,ℂ),
        (∀ t,H (0,t)=original.path t)∧(∀ t,H (1,t)=γ.path t)∧
        (∀ s,∀ t∈Ioo (0:I) 1,H (s,t)∈S k)∧
        (∀ s,(H (s,0)).re∈J∧(H (s,0)).im=0)∧
        ∀ s,(H (s,1)).re∈K∧(H (s,1)).im=f := by
  have hSquare := actual_inclusion_two_end_square B' L C Ud Um Ue Vd Vm Ve hz₀ hPin
  let g := U∘(actualProperPath β).extend
  have gm₀ : MapsTo (actualProperPath β).extend (Ioo (0:ℝ) 1) (S h) := by
    intro t ht
    rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩]
    exact β.interior _ ht
  have gc : ContinuousOn g (Ioo 0 1) := Ud.continuousOn.comp (actualProperPath β).continuous_extend.continuousOn gm₀
  have gm : MapsTo g (Ioo 0 1) (S k) := Um.comp gm₀
  have hEnd := actual_second_end_limit_of_reverse β βrev hEq hRev
  have gR : Tendsto g (𝓝[<] (1:ℝ)) (𝓝 z) := by
    refine (hR.comp hEnd).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT one_pos] with t ht
    change R' (V (T ((actualProperPath β).extend t)))=U ((actualProperPath β).extend t)
    rw [←hSquare _ (gm₀ ht)]
    exact C.l _ (gm ht)
  obtain ⟨γ,h0,h1,hγ⟩ := actual_complete_strip_path (e:=0) (f:=f) gc gm
    (hStart.mono_right nhdsWithin_le_nhds) gR (by simp) hz.2
  let γ' : ProperIdealPath k 0 f J K :=
    ⟨γ.path,γ.interior,⟨by rw [h0];simpa using hx,γ.start.2⟩,⟨by rw [h1];exact hz.1,γ.finish.2⟩⟩
  refine ⟨γ',?_ ,proper_ideal_slide_homotopy hJ hK original γ'⟩
  intro t ht
  change Q (γ.path t)∈D
  rw [hγ t ht]
  change Q (U ((actualProperPath β).extend (t:ℝ)))∈D
  rw [Path.extend_apply _ t.2]
  change Q (U (β.path t))∈D
  rw [Ue _ (β.interior t ht)]
  exact hβ t ht

end GeneralMultibrot.CanonicalFullContinuum
