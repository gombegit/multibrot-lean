/- Private general-degree AL6.3. Reverse an actual avoiding prefix
in the second coarse flower chart through the genuine inverse
transition. Its former lower endpoint has the exact prescribed
actual far/lower limit, yielding the desired avoiding suffix
with the ORIGINAL coarse interior contact as its start. -/
module
public import GeneralMultibrot.CanonicalActualWholeEssentialAvoidance

@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore (S isOpen_S)
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
set_option maxHeartbeats 1600000

theorem actual_reverse_prefix_avoiding_suffix {P Q T U:ℂ→ℂ}{h k:ℝ}
    (L:Lift P Q h k T U)(b:S h){x:ℝ}{z:ℂ}
    (η:Path (x:ℂ) (T b)){D:Set ℂ}
    (hη:∀t:I,0<t→η t∈S k∧Q (η t)∈D)
    (hLim:Tendsto U (𝓝[S k] (x:ℂ)) (𝓝 z)):
    ∃γ:Path (b:ℂ) z,∀t:I,t<1→γ t∈S h∧P (γ t)∈D:=by
  let g:ℝ→ℂ:=U∘η.symm.extend
  have hm:MapsTo η.symm.extend (Ioo 0 1) (S k):=by
    intro t ht
    rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩]
    change η (unitInterval.symm ⟨t,ht.1.le,ht.2.le⟩)∈S k
    exact (hη _ (by change 0<1-t;exact sub_pos.mpr ht.2)).1
  have gc:ContinuousOn g (Ioo 0 1):=L.d'.continuousOn.comp η.symm.continuous_extend.continuousOn hm
  have g0:Tendsto g (𝓝[>] (0:ℝ)) (𝓝 (b:ℂ)):=by
    have hη0:Tendsto η.symm.extend (𝓝[>] (0:ℝ)) (𝓝 (T b)):=by
      simpa [Path.extend_zero] using η.symm.continuous_extend.continuousAt.tendsto.mono_left
        (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)
    have he:ContinuousAt U (T b):=L.d'.continuousOn.continuousAt ((isOpen_S k).mem_nhds (L.m b.2))
    simpa [g,L.l _ b.2] using he.tendsto.comp hη0
  have g1:Tendsto g (𝓝[<] (1:ℝ)) (𝓝 z):=by
    refine hLim.comp ?_
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa [Path.extend_one] using (η.symm.continuous_extend.continuousAt (x:=(1:ℝ))).tendsto.mono_left
        (show 𝓝[<] (1:ℝ)≤𝓝 1 from nhdsWithin_le_nhds)
    · filter_upwards [Ioo_mem_nhdsLT one_pos] with t ht using hm ht
  let γ:=Path.ofContinuousOnIoo one_pos gc g0 g1
  refine ⟨γ,?_⟩
  intro t ht
  by_cases he:t=0
  · subst t
    rw [γ.source]
    have h:=hη 1 (by norm_num)
    rw [η.target,L.c _ b.2] at h
    exact ⟨b.2,h.2⟩
  have hi:t∈Ioo (0:I) 1:=⟨lt_of_le_of_ne t.2.1 (Ne.symm he),ht⟩
  have hγ:γ t=g (t:ℝ):=by
    have he:=Path.ofContinuousOnIoo_apply_of_mem_Ioo one_pos gc g0 g1 hi
    simpa [γ,AffineMap.lineMap_apply_ring] using he
  rw [hγ]
  refine ⟨L.m' (hm hi),?_⟩
  change P (U (η.symm.extend (t:ℝ)))∈D
  rw [L.symm.c _ (hm hi),Path.extend_apply _ t.2]
  change Q (η (unitInterval.symm t))∈D
  exact (hη _ (by change 0<1-(t:ℝ);exact sub_pos.mpr ht)).2

/-- A nontrivial coarse ordinary reverse prefix lands on the
actual original far line, in the image of its exact ordinary
real side marked interval, preserving both the real side and
the old coarse ideal transition. -/
theorem actual_reverse_prefix_nontrivial_suffix {ι:Type*}{Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    (H:Sys Y N P h)(a:Arc P h)(b:S (h a.e)){x l u:ℝ}(hx:x∈Ioo l u)
    (η:Path (x:ℂ) (a.T b)){D:Set ℂ}
    (hη:∀t:I,0<t→η t∈S (h a.f)∧P a.f (η t)∈D)
    {r:ℝ→ℝ}(hr:∀s:ℝ,Tendsto a.T' (𝓝[S (h a.f)] (s:ℂ)) (𝓝[S (h a.e)] ((r s:ℂ)+(h a.e:ℂ)*Complex.I))):
    ∃z:ℂ,z.re∈r '' Ioo l u∧z.im=h a.e∧
      ∃γ:Path (b:ℂ) z,∀t:I,t<1→γ t∈S (h a.e)∧P a.e (γ t)∈D:=by
  let z:ℂ:=(r x:ℂ)+(h a.e:ℂ)*Complex.I
  obtain ⟨γ,hγ⟩:=actual_reverse_prefix_avoiding_suffix a.L b η hη ((hr x).mono_right nhdsWithin_le_nhds)
  exact ⟨z,by simpa [z] using (show r x∈r '' Ioo l u from ⟨x,hx,rfl⟩),by simp[z],γ,hγ⟩

end GeneralMultibrot.CanonicalFullContinuum
