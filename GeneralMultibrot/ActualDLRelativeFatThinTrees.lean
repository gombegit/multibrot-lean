/- The two true invariant DL prunings of a SINGLE physical
older bush in an arbitrary absolute residue. Its base return is
f^[p₀], not necessarily f. No disconnected union of other older
phases is treated as one connected compact cap. -/
module
public import GeneralMultibrot.ActualDLFatThinTrees
public import GeneralMultibrot.ActualDLPrunedCriticalValues
@[expose] public section
noncomputable section
open Set Function
open GeneralMultibrot.ActualDLStageGeometry GeneralMultibrot.ActualDLActualTree
open GeneralMultibrot.ActualDLPruningSectorFamily GeneralMultibrot.ActualDLMaximalPruning
open GeneralMultibrot.PolynomialCovering GeneralMultibrot.ActualDLPrunedCriticalValues
namespace GeneralMultibrot.ActualDLRelativeFatThinTrees
set_option maxHeartbeats 1800000

/-- Genuine relative fat and thin compact full trees in one
older cap, with absolute step p₀ and p₀ times second-level
relative period. All retained physical petal materials and all
positive actual critical values in that same cap are exact. -/
theorem actual_relative_fat_thin_trees {d n N p₀ p₁ i₀ i₁ r:ℕ}{hd:2≤d}{c x y:ℂ}
    {A B P Q:ℝ}{K K' E:Set ℂ}
    (hc:c∈multibrotSet d)(G:Level (n:=n) hd c x A B K)(H:Level (n:=N) hd c y P Q K')
    (hp₀:0<p₀)(hp₀n:p₀∣n)(hp₁:0<p₁)(hp₁N:p₁∣N)(hp:p₀∣p₁)
    (hE:IsCompact E)(hEc:IsConnected E)(hEf:IsPreconnected Eᶜ)
    (hEG:E⊆filledJuliaSet d c)(hEM:MapsTo ((criticalIter d c)^[p₀]) E E)(hAtt:Attached hd c E)
    (hAnchor:(E∩((criticalIter d c)^[i₀] ''K)).Nonempty)
    (hNext:(E∩((criticalIter d c)^[i₁] ''K')).Nonempty)
    (hNest:((criticalIter d c)^[i₁] ''K')⊆((criticalIter d c)^[r] ''K)):
    let T:=Tree G p₀ i₀ E
    let Y:=Tree H p₁ i₁ T
    IsCompact T∧IsConnected T∧IsPreconnected Tᶜ∧MapsTo ((criticalIter d c)^[p₀]) T T∧
      Attached hd c T∧(∀i:Fin n,i.val%p₀=i₀%p₀→T∩G.W i⊆((criticalIter d c)^[i.val] ''K))∧
      (∀j:ℕ,((criticalIter d c)^[j] ''K)∩E⊆T)∧
      IsCompact Y∧IsConnected Y∧IsPreconnected Yᶜ∧MapsTo ((criticalIter d c)^[p₁]) Y Y∧
      Attached hd c Y∧(∀i:Fin N,i.val%p₁=i₁%p₁→Y∩H.W i⊆((criticalIter d c)^[i.val] ''K'))∧
      (∀j:ℕ,((criticalIter d c)^[j] ''K')∩T⊆Y)∧
      ∀t:ℕ,E∩criticalValueSet d c t⊆T∧E∩criticalValueSet d c t⊆Y:=by
  let f:=criticalIter d c
  let T:=Tree G p₀ i₀ E
  let Y:=Tree H p₁ i₁ T
  obtain ⟨hTc,hTcon,hTf,hTM,hTstrip,hTmat,hTfree⟩:=actual_DL_selected_strip_tree hc G hp₀ hp₀n hE hEc hEf hEG hEM hAnchor
  obtain ⟨z,hzE,hzK⟩:=hAnchor
  have hzT:z∈T:=hTmat i₀ ⟨hzK,hzE⟩
  have hTatt:=actual_DL_selected_tree_attached hc G hEc.isPreconnected hEG hAtt hzT
  have hTG:T⊆filledJuliaSet d c:=fun w hw=>hEG hw.1
  obtain ⟨w,hwE,hwK⟩:=hNext
  have hwT:w∈T:=hTmat r ⟨hNest hwK,hwE⟩
  have hTM':MapsTo (f^[p₁]) T T:=by
    obtain ⟨k,hk⟩:=hp
    rw[hk,iterate_mul];exact hTM.iterate k
  obtain ⟨hYc,hYcon,hYf,hYM,hYstrip,hYmat,hYfree⟩:=actual_DL_selected_strip_tree hc H hp₁ hp₁N hTc hTcon hTf hTG hTM'
    (show (T∩(f^[i₁] ''K')).Nonempty from ⟨w,hwT,hwK⟩)
  have hwY:w∈Y:=hYmat i₁ ⟨hwK,hwT⟩
  have hYatt:=actual_DL_selected_tree_attached hc H hTcon.isPreconnected hTG hTatt hwY
  refine ⟨hTc,hTcon,hTf,hTM,hTatt,hTstrip,hTmat,hYc,hYcon,hYf,hYM,hYatt,hYstrip,hYmat,?_⟩
  intro t
  have hRet:=actual_tree_retains_critical_values (E:=E) G p₀ i₀ t
  exact ⟨hRet,fun z hz=>actual_tree_retains_critical_values H p₁ i₁ t ⟨hRet hz,hz.2⟩⟩

end GeneralMultibrot.ActualDLRelativeFatThinTrees
