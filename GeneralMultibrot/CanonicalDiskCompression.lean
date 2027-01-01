/-
Private general-degree Multibrot. Compress a true bounded simply
connected physical disk into any neighborhood of one full continuum
inside it, fixing a whole (smaller) neighborhood of that continuum.
Use its checked actual complete cyclic annular chart to descend the
radial compression through all deck translates. This supplies the
topological core of AL §1.1 pi_1 reflection without boundary LC.
-/
module
public import GeneralMultibrot.CanonicalActualAnnularChart
public import Mathlib.Topology.Maps.OpenQuotient

@[expose] public section
open Set Filter Topology Function Complex Metric Bornology unitInterval
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.BoundedCoverWidth (verticalStrip)
open GeneralMultibrot.BoundedLocalBranches (strip_open)
open GeneralMultibrot.AnnularTurnLift
open GeneralMultibrot.AnnularCollarCover (strip_period_int)
open GeneralMultibrot.AnnularMarking (strip_add_int_deck)

def compressStrip (a : ℝ) (t : I) (z : ℂ) : ℂ :=
  (((1-(t:ℝ))*z.re+(t:ℝ)*min z.re a:ℝ):ℂ)+(z.im:ℂ)*Complex.I

lemma compressStrip_cont (a : ℝ) : Continuous (fun q : I × ℂ =>compressStrip a q.1 q.2) := by
  unfold compressStrip
  fun_prop

lemma compressStrip_mem {h a : ℝ} (ha : 0<a) {z : ℂ} (hz : z∈verticalStrip h) (t : I) :
    compressStrip a t z∈verticalStrip h := by
  have hmin : 0<min z.re a := lt_min hz.1 ha
  have hm : min z.re a≤z.re := min_le_left _ _
  change 0<(compressStrip a t z).re ∧ (compressStrip a t z).re<h
  simp [compressStrip]
  constructor
  · nlinarith [t.2.1,t.2.2,mul_nonneg t.2.1 (sub_nonneg.mpr hm),
      mul_nonneg (sub_nonneg.mpr t.2.2) (sub_nonneg.mpr hm)]
  · nlinarith [t.2.1,mul_nonneg t.2.1 (sub_nonneg.mpr hm),hz.2]

lemma compressStrip_fixed {a : ℝ} {z : ℂ} (hz : z.re≤a) (t : I) :
    compressStrip a t z=z := by
  dsimp [compressStrip]
  rw [min_eq_left hz,show (1-(t:ℝ))*z.re+(t:ℝ)*z.re=z.re by ring]
  exact Complex.re_add_im _

lemma compressStrip_deck (a : ℝ) (t : I) (z : ℂ) (n : ℤ) :
    compressStrip a t (z+(n:ℂ)*Complex.I)=compressStrip a t z+(n:ℂ)*Complex.I := by
  simp [compressStrip,Complex.mul_im,Complex.mul_re]
  push_cast
  ring

lemma compressStrip_zero (a : ℝ) (z : ℂ) : compressStrip a 0 z=z := by
  simpa [compressStrip] using Complex.re_add_im z
lemma compressStrip_one_re (a : ℝ) (z : ℂ) : (compressStrip a 1 z).re≤a := by
  simp [compressStrip]

structure DiskCompression (U K O : Set ℂ) where
  H : C(I×U,U)
  atZero : ∀ z : U,H (0,z)=z
  final : ∀ z : U,(H (1,z):ℂ)∈O
  stable : ∀ (t : I) (z : U),H (t,H (1,z))=H (1,z)
  preserve : ∀ (t : I) (z : U),(z:ℂ)∉K→(H (t,z):ℂ)∉K
  fixed : Set ℂ
  fixedOpen : IsOpen fixed
  coversK : K⊆fixed
  eqOn : ∀ (t : I) (z : U),(z:ℂ)∈fixed→H (t,z)=z

/-- Actual deformation of an open physical disk outside a common full
compact hole, through its genuine annular cover. It is the identity
near that entire compact continuum, and its final image lies in the
given neighborhood. It need not preserve any outer boundary points. -/
theorem actual_disk_compression {U K O : Set ℂ}
    (hU : IsOpen U) (hUs : IsSimplyConnected U) (hUb : IsBounded U)
    (hK : IsCompact K) (hKc : IsPreconnected K) (hKf : IsPreconnected Kᶜ)
    (hKn : K.Nontrivial) (hKU : K⊆U) (hO : IsOpen O) (hKO : K⊆O) :
    Nonempty (DiskCompression U K O) := by
  classical
  obtain ⟨R,h,A,hs,hFib,_,hLow,hOnto⟩ :=
    actual_annular_chart hU hUs hUb hK hKc hKf hKn hKU
  obtain ⟨δ,hδ,hδO⟩ := hLow O (hO.mem_nhdsSet.mpr hKO)
  let a := min h δ/2
  have ha : 0<a := half_pos (lt_min A.pos hδ)
  have hah : a<h := (half_lt_self (lt_min A.pos hδ)).trans_le (min_le_left _ _)
  have haδ : a<δ := (half_lt_self (lt_min A.pos hδ)).trans_le (min_le_right _ _)
  let V := U\K
  have hV : IsOpen V := hU.sdiff hK.isClosed
  let p : verticalStrip h→V := A.maps.restrict
  have hps : Surjective p := fun y=>by
    obtain ⟨z,hz,he⟩ := hs y y.2
    exact ⟨⟨z,hz⟩,Subtype.ext he⟩
  have hpc : Continuous p := A.cover.continuous
  have hpo : IsOpenMap p := A.cover.isOpenMap
  have hpquot : IsOpenQuotientMap p := ⟨hps,hpc,hpo⟩
  choose g hg using hps
  let F : I×V→ℂ := fun q=>R (compressStrip a q.1 (g q.2))
  have hFp : ∀ t : I,∀ z : verticalStrip h,F (t,p z)=R (compressStrip a t z) := by
    intro t z
    have hpeq : R (g (p z):ℂ)=R (z:ℂ) := congrArg Subtype.val (hg (p z))
    obtain ⟨n,hn⟩ := hFib _ z.2 _ (g (p z)).2 hpeq.symm
    change R (compressStrip a t (g (p z):ℂ))=_
    rw [hn,compressStrip_deck,strip_period_int A.period (compressStrip_mem ha z.2 t) n]
  have hFc : Continuous F := (IsOpenQuotientMap.id.prodMap hpquot).isQuotientMap.continuous_iff.mpr (by
    have h1 : Continuous (fun q : I × verticalStrip h =>compressStrip a q.1 (q.2:ℂ)) :=
      (compressStrip_cont a).comp (continuous_id.prodMap continuous_subtype_val)
    have h2 : Continuous (fun q : I × verticalStrip h =>R (compressStrip a q.1 (q.2:ℂ))) :=
      A.holo.continuousOn.comp_continuous h1 (fun q=>compressStrip_mem ha q.2.2 q.1)
    exact h2.congr (fun q=>(hFp q.1 q.2).symm))
  have hFm : ∀ t : I,∀ v : V,F (t,v)∈V := fun t v=>A.maps (compressStrip_mem ha (g v).2 t)
  let H : I×U→ℂ := fun q=>if hz : (q.2:ℂ)∈K then (q.2:ℂ) else F (q.1,⟨q.2, q.2.2,hz⟩)
  have hHm : ∀ q,H q∈U := by
    intro q
    dsimp [H]
    split_ifs with hh
    · exact q.2.2
    · exact (hFm q.1 ⟨q.2,q.2.2,hh⟩).1
  obtain ⟨W,hW,hWsmall⟩ := hOnto a ha
  obtain ⟨W',hW'o,hKW',hWW⟩ := mem_nhdsSet_iff_exists.mp hW
  have hHfixed : ∀ t : I,∀ z : U,(z:ℂ)∈W'→H (t,z)=z := by
    intro t z hz
    by_cases hzK : (z:ℂ)∈K
    · simp [H,hzK]
    · let v : V := ⟨z,z.2,hzK⟩
      obtain ⟨w,hw,hwz⟩ := hWsmall ⟨hWW hz,v.2⟩
      have hw' : w∈verticalStrip h := ⟨hw.1,hw.2.trans_le (min_le_right _ _)⟩
      have hwp : p ⟨w,hw'⟩=v := Subtype.ext hwz
      change (if hz : (z:ℂ)∈K then (z:ℂ) else F (t,⟨z,z.2,hz⟩))=z
      rw [dif_neg hzK]
      change F (t,v)=z
      rw [←hwp,hFp,compressStrip_fixed (hw.2.le.trans (min_le_left _ _)),hwz]
  have hHc : Continuous H := by
    rw [continuous_iff_continuousAt]
    intro q
    by_cases hz : (q.2:ℂ)∈K
    · have hev : ∀ᶠ q' : I×U in 𝓝 q,(q'.2:ℂ)∈W' :=
        (continuous_subtype_val.comp continuous_snd).continuousAt.eventually (hW'o.mem_nhds (hKW' hz))
      exact ((continuous_subtype_val.comp continuous_snd).continuousAt.congr
        (hev.mono fun q' hq'=>(hHfixed q'.1 q'.2 hq').symm))
    · let D : Set (I×U) := {q : I×U | (q.2:ℂ)∉K}
      have hDo : IsOpen D := hK.isClosed.isOpen_compl.preimage (continuous_subtype_val.comp continuous_snd)
      have hD : q∈D := hz
      have hH : ContinuousOn H D := by
        rw [continuousOn_iff_continuous_restrict]
        have hc : Continuous (fun q : D=>(q.1.1,(⟨q.1.2,q.1.2.2,q.2⟩:V))) :=
          (continuous_fst.comp continuous_subtype_val).prodMk
            ((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _)
        exact (hFc.comp hc).congr (fun q=>by dsimp [H];rw [dif_neg (show (q.1.2:ℂ)∉K from q.2)])
      exact hH.continuousAt (hDo.mem_nhds hD)
  let HH : C(I×U,U) := ⟨fun q=>⟨H q,hHm q⟩,hHc.subtype_mk _⟩
  refine ⟨⟨HH,?_,?_,?_,?_,W',hW'o,hKW',fun t z hz=>Subtype.ext (hHfixed t z hz)⟩⟩
  · intro z
    apply Subtype.ext
    change H (0,z)=z
    by_cases hz : (z:ℂ)∈K
    · simp [H,hz]
    · let v : V := ⟨z,z.2,hz⟩
      dsimp [H]
      rw [dif_neg hz]
      change F (0,v)=z
      rw [←hg v,hFp,compressStrip_zero]
      exact congrArg Subtype.val (hg v)
  · intro z
    change H (1,z)∈O
    by_cases hz : (z:ℂ)∈K
    · simpa [H,hz] using hKO hz
    · dsimp [H]
      rw [dif_neg hz]
      exact hδO _ (compressStrip_mem ha (g ⟨z,z.2,hz⟩).2 1)
        ((compressStrip_one_re a (g ⟨z,z.2,hz⟩)).trans_lt haδ)
  · intro t z
    by_cases hz : (z:ℂ)∈K
    · have h1 : HH (1,z)=z := Subtype.ext (hHfixed 1 z (hKW' hz))
      rw [h1]
      exact Subtype.ext (hHfixed t z (hKW' hz))
    · let v : V := ⟨z,z.2,hz⟩
      let w := g v
      have hVw : compressStrip a 1 (w:ℂ)∈verticalStrip h := compressStrip_mem ha w.2 1
      let w' : verticalStrip h := ⟨compressStrip a 1 (w:ℂ),hVw⟩
      have hv : p w=v := hg v
      have h1 : (HH (1,z):ℂ)=R w' := by
        change H (1,z)=_
        dsimp [H]
        rw [dif_neg hz]
      have hz' : (HH (1,z):ℂ)∉K := h1.symm ▸ (A.maps w'.2).2
      let v' : V := ⟨HH (1,z),(HH (1,z)).2,hz'⟩
      have hv' : p w'=v' := Subtype.ext h1.symm
      apply Subtype.ext
      change H (t,HH (1,z))=(HH (1,z):ℂ)
      dsimp [H]
      rw [dif_neg hz']
      change F (t,v')=_
      rw [←hv',hFp,compressStrip_fixed (compressStrip_one_re a w) t,h1]
  · intro t z hz
    change H (t,z)∉K
    dsimp [H]
    rw [dif_neg hz]
    exact (hFm t ⟨z,z.2,hz⟩).2

end GeneralMultibrot.CanonicalFullContinuum
