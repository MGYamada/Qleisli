//! Discover fenced examples only in line documentation of captured local modules.
// Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.

use super::{Failure, TestSource};
use crate::{
    digest::sha256,
    frontend::{
        lexer,
        project::{ModuleOrigin, Project},
    },
};
use std::{path::Path, rc::Rc};

struct Fence {
    line: usize,
    column: usize,
    marker: char,
    length: usize,
    code: Option<String>,
}

impl Fence {
    fn unclosed(&self, file: &str) -> Failure {
        Failure(
            "malformed_test",
            format!("{file}:{}:{}: unclosed qlt fence", self.line, self.column),
        )
    }
}

pub(super) fn examples(project: &Project, root: &Path) -> Result<Vec<TestSource>, Failure> {
    let mut modules: Vec<_> = project
        .modules
        .values()
        .filter(|m| m.origin == ModuleOrigin::Local)
        .collect();
    modules.sort_by_key(|m| &m.path);
    let mut files = Vec::new();
    let mut total = 0;
    for module in modules {
        let file = module
            .path
            .strip_prefix(root)
            .ok()
            .and_then(Path::to_str)
            .ok_or_else(|| Failure("source_error", "missing relative UTF-8 module path".into()))?
            .replace(std::path::MAIN_SEPARATOR, "/");
        let source = &module.source;
        if !source.contains("qlt") {
            continue;
        }
        // A line that looks like /// inside a nested block comment is not documentation.
        let (_, comments) = lexer::lex_documented(source)
            .map_err(|e| Failure("source_error", format!("{file}: {e}")))?;
        let mut docs = comments.into_iter().peekable();
        let digest = Rc::<str>::from(sha256(source.as_bytes()));
        let mut fence: Option<Fence> = None;
        let mut offset = 0;
        for (index, line) in source.split_inclusive('\n').enumerate() {
            let start = offset;
            offset += line.len();
            let content = line.trim_start();
            let indent = line.len() - content.len();
            while docs.next_if(|c| c.span.start < start + indent).is_some() {}
            let doc = docs.next_if(|c| c.span.start == start + indent && content.starts_with("//"));
            let Some(doc) = doc else {
                if let Some(open) = fence.take() {
                    if open.code.is_some() {
                        return Err(open.unclosed(&file));
                    }
                }
                continue;
            };
            let text = doc.text.trim();
            if let Some(open) = &mut fence {
                if text.len() >= open.length && text.chars().all(|ch| ch == open.marker) {
                    if let Some(code) = open.code.take() {
                        if files.len() >= 256 {
                            return Err(Failure(
                                "work_limit",
                                "suite exceeds 256 documentation blocks".into(),
                            ));
                        }
                        files.push(TestSource {
                            file: file.clone(),
                            source: code,
                            digest: digest.clone(),
                            offset: open.line,
                        });
                    }
                    fence = None;
                } else if let Some(code) = &mut open.code {
                    total += line.len();
                    if code.len() + line.len() > 64 * 1024 || total > 1024 * 1024 {
                        return Err(Failure(
                            "work_limit",
                            "documentation exceeds 64 KiB per block or 1 MiB total".into(),
                        ));
                    }
                    // Keep the original columns (including indentation) and CRLF.
                    code.push_str(&line[..indent]);
                    code.push_str("   ");
                    code.push_str(&content[3..]);
                }
            } else if let Some(marker @ ('`' | '~')) = text.chars().next() {
                let length = text.chars().take_while(|&ch| ch == marker).count();
                if length >= 3 {
                    fence = Some(Fence {
                        line: index + 1,
                        column: line.chars().take_while(|&ch| ch != marker).count() + 1,
                        marker,
                        length,
                        code: (text[length..].trim() == "qlt").then(String::new),
                    });
                }
            }
        }
        if let Some(open) = fence.filter(|f| f.code.is_some()) {
            return Err(open.unclosed(&file));
        }
    }
    Ok(files)
}
