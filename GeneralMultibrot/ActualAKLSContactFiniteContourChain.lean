/- Actual continuous fundamental representative and a complete
finite strictly nested contour chain, including the exact outer
base and its contracted inner translate.  The permutation is
selected by physical compact maximal radii, not symbolic labels. -/
module
public import GeneralMultibrot.ActualAKLSContactTranslateSelection
public import Mathlib.Data.Finset.Sort

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot.ActualAKLSContactContourNesting
open GeneralMultibrot.ActualAKLSContactTranslateSelection
namespace GeneralMultibrot.ActualAKLSContactFiniteContourChain
set_option maxHeartbeats 4500000

def offContours (a:ℂ)(D:Set ℂ):Set ℂ:={w|w≠0∧∀m:ℤ,a^m*w∉frontier D}

theorem actual_continuous_fundamental_representative {a:ℂ}(ha0:a≠0)(ha:‖a‖<1)
    {D:Set ℂ}(hD:IsOpen D)(hDb:Bornology.IsBounded D)(hD0:0∈D)
    (hNest:scale a 1 (closure D)⊆D):
    ∃k:ℂ→ℤ,
      (∀w∈offContours a D,a^(k w)*w∈D\scale a 1 (closure D))∧
      ContinuousOn (fun w:ℂ=>a^(k w)*w) (offContours a D)∧
      (∀w∈offContours a D,∀n:ℤ,a^n*w∈offContours a D∧
        k (a^n*w)=k w-n∧a^(k (a^n*w))*(a^n*w)=a^(k w)*w)∧
      ∀w∈offContours a D,∀n:ℤ,a^n*w∈D\scale a 1 (closure D)→n=k w:=by
  classical
  let A:=offContours a D
  let S:=D\scale a 1 (closure D)
  have hSo:IsOpen S:=hD.sdiff (by
    have he:scale a 1 (closure D)=(Homeomorph.mulLeft₀ a ha0) '' closure D:=by
      simp [scale]
    rw [he]
    exact (Homeomorph.mulLeft₀ a ha0).isClosedMap _ isClosed_closure)
  have hEx(w:ℂ)(hw:w∈A):∃!n:ℤ,a^n*w∈S:=
    actual_unique_point_fundamental_translate ha0 ha hD hDb hD0 hNest hw.1 hw.2
  let k:ℂ→ℤ:=fun w=>if h:w∈A then Classical.choose (hEx w h) else 0
  have hSel(w:ℂ)(hw:w∈A):a^(k w)*w∈S:=by
    rw [show k w=Classical.choose (hEx w hw) from dif_pos hw]
    exact (Classical.choose_spec (hEx w hw)).1
  have hUniq(w:ℂ)(hw:w∈A)(n:ℤ)(hn:a^n*w∈S):n=k w:=by
    rw [show k w=Classical.choose (hEx w hw) from dif_pos hw]
    exact (Classical.choose_spec (hEx w hw)).2 n hn
  refine ⟨k,hSel,?_,?_,hUniq⟩
  · intro w hw
    have hCont:Continuous (fun v:ℂ=>a^(k w)*v):=continuous_const.mul continuous_id
    have hN:(fun v:ℂ=>a^(k w)*v) ⁻¹' S∈𝓝[A] w:=
      mem_nhdsWithin_of_mem_nhds ((hSo.preimage hCont).mem_nhds (hSel w hw))
    have hEv:(fun v:ℂ=>a^(k v)*v)=ᶠ[𝓝[A] w] (fun v:ℂ=>a^(k w)*v):=by
      filter_upwards [hN,self_mem_nhdsWithin] with v hv hA
      have he:=hUniq v hA (k w) hv
      rw [he]
    exact hCont.continuousWithinAt.congr_of_eventuallyEq_of_mem hEv hw
  · intro w hw n
    have hW:a^n*w∈A:=by
      refine ⟨mul_ne_zero (zpow_ne_zero _ ha0) hw.1,?_⟩
      intro j
      rw [←mul_assoc,←zpow_add₀ ha0]
      exact hw.2 (j+n)
    have he:a^(k w-n)*(a^n*w)=a^(k w)*w:=by
      rw [←mul_assoc,←zpow_add₀ ha0,sub_add_cancel]
    have hk:=hUniq _ hW (k w-n) (he.symm ▸ hSel w hw)
    exact ⟨hW,hk.symm,by rw [←hk,he]⟩

lemma positive_max_disk {F:ℂ≃ₜℂ}(hF0:0∈disk F)
    {z:ℂ}(hz:IsMaxOn norm (closedDisk F) z):0<‖z‖:=by
  have hF1:F 1∈closedDisk F:=contour_subset_closedDisk F
    (mem_image_of_mem _ (mem_sphere_zero_iff_norm.2 norm_one))
  have hF1ne:F 1≠0:=fun he=>disjoint_left.1 (contour_disjoint_disk F)
    (mem_image_of_mem _ (mem_sphere_zero_iff_norm.2 norm_one)) (he.symm ▸ hF0)
  exact (norm_pos_iff.2 hF1ne).trans_le (hz hF1)

lemma actual_strict_radial_order_of_nested {F G:ℂ≃ₜℂ}
    (hNest:closedDisk F⊆disk G){z w:ℂ}(hz:z∈closedDisk F)(hz0:0<‖z‖)
    (hw:IsMaxOn norm (closedDisk G) w):‖z‖<‖w‖:=by
  let U:=(fun t:ℝ=>(t:ℂ)*z) ⁻¹' disk G
  have hU:IsOpen U:=(disk_open G).preimage (by fun_prop)
  have h1:(1:ℝ)∈U:=by simpa [U] using hNest hz
  obtain ⟨δ,hδ,hB⟩:=Metric.isOpen_iff.1 hU 1 h1
  let t:ℝ:=1+δ/2
  have ht:1<t:=by dsimp [t];linarith
  have htB:t∈ball (1:ℝ) δ:=by
    rw [mem_ball,Real.dist_eq,show t-1=δ/2 by dsimp [t];ring,abs_of_pos (by positivity)]
    linarith
  have hZ:(t:ℂ)*z∈disk G:=hB htB
  have hNorm:‖(t:ℂ)*z‖≤‖w‖:=hw (disk_subset_closedDisk G hZ)
  rw [norm_mul,norm_real,Real.norm_of_nonneg (one_pos.trans ht).le] at hNorm
  nlinarith [mul_pos (sub_pos.2 ht) hz0]

/-- Finite sorted actual contours.  Every strictly interior contour
is the unique individual translate; the two endpoints are literally
the base homeomorphism and its one contracting translate. -/
theorem actual_finite_fundamental_contour_chain {a:ℂ}(ha0:a≠0)(ha:‖a‖<1)
    {F:ℂ≃ₜℂ}(hF0:0∈disk F)
    (hNest:scale a 1 (closedDisk F)⊆disk F)
    {m:ℕ}(G:Fin m→ℂ≃ₜℂ)(hG0:∀i,0∈disk (G i))
    (hFDis:∀i n,Disjoint (contour F) (scale a n (contour (G i))))
    (hPair:∀i j,i≠j→∀k l:ℤ,Disjoint (scale a k (contour (G i))) (scale a l (contour (G j)))):
    ∃k:Fin m→ℤ,∃e:Fin m≃Fin m,∃Q:ℕ→ℂ≃ₜℂ,
      (∀i,scale a 1 (closedDisk F)⊆scale a (k i) (disk (G i))∧
        scale a (k i) (closedDisk (G i))⊆disk F)∧
      (∀i j:Fin m,i<j→closedDisk (scaledHomeo a ha0 (k (e j)) (G (e j)))⊆
        disk (scaledHomeo a ha0 (k (e i)) (G (e i))))∧
      Q 0=F∧Q (m+1)=scaledHomeo a ha0 1 F∧
      (∀i:Fin m,Q (i.val+1)=scaledHomeo a ha0 (k (e i)) (G (e i)))∧
      (∀i≤m+1,0∈disk (Q i))∧
      ∀i j,i<j→j≤m+1→closedDisk (Q j)⊆disk (Q i):=by
  classical
  have hT(i:Fin m):∃n:ℤ,scale a 1 (closedDisk F)⊆scale a n (disk (G i))∧
      scale a n (closedDisk (G i))⊆disk F:=
    (actual_unique_contour_translate ha0 ha hF0 (hG0 i) hNest (hFDis i)).exists
  choose k hk using hT
  let J(i:Fin m):ℂ≃ₜℂ:=scaledHomeo a ha0 (k i) (G i)
  have hJ0(i:Fin m):0∈disk (J i):=by rw [scaled_disk];exact scale_image_zero ha0 _ (hG0 i)
  have hJF(i:Fin m):closedDisk (J i)⊆disk F:=by rw [scaled_closedDisk];exact (hk i).2
  have hFJ(i:Fin m):closedDisk (scaledHomeo a ha0 1 F)⊆disk (J i):=by
    rw [scaled_closedDisk,scaled_disk];exact (hk i).1
  have hNesting(i j:Fin m)(hne:i≠j):closedDisk (J i)⊆disk (J j)∨closedDisk (J j)⊆disk (J i):=
    actual_disjoint_contours_strictly_nested (hJ0 i) (hJ0 j) (by
      rw [scaled_contour,scaled_contour];exact hPair i j hne _ _)
  have hMax(i:Fin m):∃p:ℂ,p∈closedDisk (J i)∧IsMaxOn norm (closedDisk (J i)) p:=
    (closedDisk_compact (J i)).exists_isMaxOn ⟨0,disk_subset_closedDisk _ (hJ0 i)⟩ continuous_norm.continuousOn
  choose p hp hpm using hMax
  let f:Fin m→ℝ:=fun i=>-‖p i‖
  have hStrict(i j:Fin m)(h:closedDisk (J i)⊆disk (J j)):f j<f i:=by
    dsimp [f]
    exact neg_lt_neg (actual_strict_radial_order_of_nested h (hp i) (positive_max_disk (hJ0 i) (hpm i)) (hpm j))
  have hInj:Injective f:=by
    intro i j he
    by_contra hn
    rcases hNesting i j hn with h|h
    · have H:=hStrict i j h
      rw [he] at H
      exact (lt_irrefl _ H)
    · have H:=hStrict j i h
      rw [he] at H
      exact (lt_irrefl _ H)
  let T:=Finset.univ.image f
  have hTC:T.card=m:=by rw [Finset.card_image_of_injective _ hInj,Finset.card_univ,Fintype.card_fin]
  let E:=T.orderEmbOfFin hTC
  have hER:range E=(T:Set ℝ):=Finset.range_orderEmbOfFin T hTC
  have hSource(i:Fin m):∃g:Fin m,E i=f g:=by
    have hM:E i∈T:=T.orderEmbOfFin_mem hTC i
    obtain ⟨g,_,hg⟩:=Finset.mem_image.1 hM
    exact ⟨g,hg.symm⟩
  choose g hg using hSource
  have hgi:Injective g:=by
    intro i j he
    apply E.injective
    rw [hg,hg,he]
  have hgs:Surjective g:=by
    intro j
    have hM:f j∈(T:Set ℝ):=Finset.mem_image.2 ⟨j,Finset.mem_univ _,rfl⟩
    obtain ⟨i,he⟩:=hER.symm ▸ hM
    exact ⟨i,hInj ((hg i).symm.trans he)⟩
  let e:=Equiv.ofBijective g ⟨hgi,hgs⟩
  have hSorted(i j:Fin m)(hij:i<j):closedDisk (J (e j))⊆disk (J (e i)):=by
    have hE:f (e i)<f (e j):=by
      change f (g i)<f (g j)
      rw [←hg,←hg]
      exact E.strictMono hij
    rcases hNesting (e i) (e j) (fun he=>hij.ne (e.injective he)) with h|h
    · exact False.elim ((not_lt_of_ge (hStrict _ _ h).le) hE)
    · exact h
  let Q:ℕ→ℂ≃ₜℂ:=fun n=>if n=0 then F else if h:n-1<m then J (e ⟨n-1,h⟩) else scaledHomeo a ha0 1 F
  have hQ0:Q 0=F:=by simp [Q]
  have hQL:Q (m+1)=scaledHomeo a ha0 1 F:=by simp [Q]
  have hQ(i:Fin m):Q (i.val+1)=J (e i):=by
    simp only [Q,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,i.isLt,dite_true]
  have hLast0:0∈disk (scaledHomeo a ha0 1 F):=by rw [scaled_disk];exact scale_image_zero ha0 _ hF0
  refine ⟨k,e,Q,hk,hSorted,hQ0,hQL,hQ,?_,?_⟩
  · intro i hi
    by_cases hz:i=0
    · rw [hz,hQ0];exact hF0
    by_cases hl:i=m+1
    · rw [hl,hQL];exact hLast0
    have him:i-1<m:=by omega
    have he:(i-1)+1=i:=by omega
    rw [←he,hQ ⟨i-1,him⟩]
    exact hJ0 _
  · intro i j hij hj
    by_cases hi0:i=0
    · subst i
      rw [hQ0]
      by_cases hjL:j=m+1
      · rw [hjL,hQL,scaled_closedDisk];exact hNest
      · have hjm:j-1<m:=by omega
        have he:(j-1)+1=j:=by omega
        rw [←he,hQ ⟨j-1,hjm⟩]
        exact hJF _
    · have hi:i-1<m:=by omega
      have he:(i-1)+1=i:=by omega
      rw [←he,hQ ⟨i-1,hi⟩]
      by_cases hjL:j=m+1
      · rw [hjL,hQL];exact hFJ _
      · have hjm:j-1<m:=by omega
        have hj':(j-1)+1=j:=by omega
        rw [←hj',hQ ⟨j-1,hjm⟩]
        exact hSorted _ _ (by change i-1<j-1;omega)

end GeneralMultibrot.ActualAKLSContactFiniteContourChain
