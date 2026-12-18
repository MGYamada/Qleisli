# Qleisli logo

## Files

| File | Use |
|---|---|
| `mark/qleisli-mark.svg` | Standard mark |
| `mark/qleisli-mark-reverse.svg` | Mark for dark backgrounds |
| `mark/qleisli-mark-small.svg` | Mark for sizes of 32 px or smaller, with a wider gap and a larger chevron |
| `lockup/qleisli-stacked.svg` | Stacked lockup |
| `lockup/qleisli-stacked-reverse.svg` | Stacked lockup for dark backgrounds |
| `lockup/qleisli-horizontal.svg` | Horizontal lockup |
| `lockup/qleisli-horizontal-reverse.svg` | Horizontal lockup for dark backgrounds |
| `favicon/favicon.svg` | Favicon that adapts to the browser's light or dark color scheme |
| `favicon/favicon-tile.svg` | Square icon with a background for avatars and app icons |

All SVGs use absolute coordinates without `transform` attributes. The wordmark
uses outlines, so it renders without the font installed.

## Specifications

- **Colors** — The standard ink color is `#111111`. The reversed version uses
  `#F4F4F1`. To change the color, edit the `fill` attribute on each `<path>`.
- **Wordmark** — The wordmark uses lowercase Azeret Mono at weight 800 with
  `-0.03em` letter spacing.
- **Mark geometry** — The mark measures 100 units on each side.
  - The stroke width is 20 units.
  - Straight segments run at 0°, 45°, or 90°.
  - Corner radii are 18 units on the outside, 10 units on the inside, and
    1 unit at the cut ends.
  - The gap is 8 units in the standard mark and 12 units in the small mark.
- **Stacked lockup** — The wordmark is twice as wide as the mark. The gap
  between them is 26% of the mark's height.
- **Horizontal lockup** — The mark matches the height of the wordmark from
  its top edge to the bottom of the descender on the `q`. The gap between
  them is 30% of the mark's height.
- **Recommended clear space** — Leave at least 25% of the mark's height
  on all sides of the lockup.
- **Small sizes** — At 32 px or smaller, use `qleisli-mark-small.svg` or
  `favicon.svg`.

## Favicon

```html
<link rel="icon" href="/favicon.svg" type="image/svg+xml">
```

The set does not include an `.ico` file or a PNG for `apple-touch-icon`.
If you need either format, export it from `favicon-tile.svg`.

## Font

Azeret Mono (Displaay, Martin Vácha) is licensed under the SIL Open Font
License 1.1 (OFL). The OFL does not apply to the outlined logo. If you
bundle or redistribute the font files, include the copyright notice and
the full text of the OFL.
